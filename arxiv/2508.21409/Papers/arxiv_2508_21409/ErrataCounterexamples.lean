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

public import Papers.arxiv_2508_21409.ParetoSetup

/-!
# Verified Counterexamples and Repaired Statements for Source Discrepancies

Formalization of concrete parameter counterexamples on genuine Pareto vertex weights
($\tau = 4, q = 3$) and the corresponding sharp repaired identities and inequalities for the
three compiled-TeX discrepancies in A. J. E. M. Janssen, *Analysis of quantities determining the
critical inverse temperature in the annealed Potts model with Pareto vertex weights*
(`arXiv:2508.21409v3`).

## Main declarations

* `pareto_k_kprime_homogeneous_relation`: exact identity
  $\frac{\tau - 1}{\tau - 2}\mathcal{K}(t) - \frac{t}{\tau - 2}\mathcal{K}'(t) = \mathcal{K}_H(t)$
  for $\tau \ge 4, q > 2, t > 0$ (repairing the spurious $+t / (\tau - 2)^2$ term in `\ref{e139}`).
* `erratum_e139_counterexample`: explicit disproof of the first equation in `\ref{e139}` at
  $\tau = 4, q = 3, t = 1$.
* `paretoF0_bounds_pos`, `paretoF0_bounds_nonneg`: sharp strict bounds
  $1 - \frac{q}{e^t + q - 1} < \mathcal{F}_0(t) < 1$ on $t > 0$ and non-strict lower bound on
  $t \ge 0$ (repairing the strict lower bound at $t = 0$ in `\ref{e88}`).
* `erratum_e88_boundary_counterexample`: explicit disproof of the strict lower bound in `\ref{e88}`
  at the boundary $t = 0$ for $\tau = 4, q = 3$.
* `erratum_b3_counterexample`: explicit disproof of the misprinted coefficient
  $\frac{1}{\tau - 2}$ in `\ref{b3}` at $\tau = 4, q = 3, t = 1$.

## Source correspondence

* `2026juliArxiv.tex` (`arXiv:2508.21409v3`), Section 6
  (`\ref{e88}`, line 506), Section 8 (`\ref{e139}`, line 797), and Appendix B
  (`\ref{b3}`, line 1163).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Exact Homogeneous Reduction Identity and Counterexample to `\ref{e139}` -/

/-- Exact relation expressing the homogeneous criticality function $\mathcal{K}_H(t)$ as a linear
combination of $\mathcal{K}(t)$ and $\mathcal{K}'(t)$ for $\tau \ge 4$, $q > 2$, and $t > 0$,
repairing the extraneous $+t / (\tau - 2)^2$ term in the first equation of `\ref{e139}`:
$$\frac{\tau - 1}{\tau - 2}\mathcal{K}(t) - \frac{t}{\tau - 2}\mathcal{K}'(t) =
\ln\left(\frac{e^t + q - 1}{q}\right) - \frac{q + 1}{2q} t +
\frac{1}{2}\frac{q - 1}{e^t + q - 1} t.$$ -/
theorem pareto_k_kprime_homogeneous_relation {τ q t : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    ((τ - 1) / (τ - 2)) * annealedK (paretoWeightMeasure τ) q t -
        (t / (τ - 2)) * deriv (annealedK (paretoWeightMeasure τ) q) t =
      Real.log ((Real.exp t + q - 1) / q) - ((q + 1) / (2 * q)) * t +
        (1 / 2) * ((q - 1) / (Real.exp t + q - 1)) * t := by
  rw [paretoK_eq hτ hq ht.le, (hasDerivAt_paretoK hτ hq ht).deriv]
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hden : Real.exp t + q - 1 ≠ 0 := by
    have := Real.exp_pos t
    linarith
  field_simp
  ring

/-- Companion exact relation from `\ref{e139}` relating $\mathcal{K}'(t)$, $\mathcal{K}''(t)$, and
the homogeneous derivative $\mathcal{K}_H'(t)$ for $\tau \ge 4$, $q > 2$, and $t > 0$. -/
theorem pareto_kprime_kdoubleprime_homogeneous_relation {τ q t : ℝ}
    (hτ : 4 ≤ τ) (hq : 2 < q) (ht : 0 < t) :
    deriv (annealedK (paretoWeightMeasure τ) q) t -
        (t / (τ - 2)) * deriv (deriv (annealedK (paretoWeightMeasure τ) q)) t =
      (1 / 2) * (q - 1) * (1 / q - 1 / (Real.exp t + q - 1) -
        t * Real.exp t / (Real.exp t + q - 1) ^ 2) := by
  rw [(hasDerivAt_paretoK hτ hq ht).deriv, (hasDerivAt_deriv_paretoK hτ hq ht).deriv]
  have hτ2 : τ - 2 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hq0 : q ≠ 0 := by linarith
  have hden : Real.exp t + q - 1 ≠ 0 := by
    have := Real.exp_pos t
    linarith
  field_simp
  ring

/-- Counterexample on genuine Pareto parameters ($\tau = 4, q = 3, t = 1$) to the first equation in
`\ref{e139}` of `arXiv:2508.21409v3`: the left-hand side equals $\mathcal{K}_H(1)$, whereas the
published right-hand side adds an extraneous $1 / (\tau - 2)^2 = 1 / 4$. -/
theorem erratum_e139_counterexample :
    ((4 - 1) / (4 - 2)) * annealedK (paretoWeightMeasure 4) 3 1 -
        (1 / (4 - 2)) * deriv (annealedK (paretoWeightMeasure 4) 3) 1 ≠
      (Real.log ((Real.exp 1 + 3 - 1) / 3) - ((3 + 1) / (2 * 3)) * 1 +
        (1 / 2) * ((3 - 1) / (Real.exp 1 + 3 - 1)) * 1) + 1 / (4 - 2) ^ 2 := by
  rw [pareto_k_kprime_homogeneous_relation (by norm_num) (by norm_num) zero_lt_one]
  norm_num

/-! ### Sharp Bounds for $\mathcal{F}_0(t)$ and Boundary Counterexample to `\ref{e88}` -/

/-- Strict bounds on the normalized response function $\mathcal{F}_0(t)$ for $\tau > 2$, $q > 2$,
and strictly positive $t > 0$, repairing the strict lower bound domain in `\ref{e88}`:
$$1 - \frac{q}{e^t + q - 1} < \mathcal{F}_0(t) < 1.$$ -/
theorem paretoF0_bounds_pos {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 < t) :
    1 - q / (Real.exp t + q - 1) < annealedF0 (paretoWeightMeasure τ) q t ∧
      annealedF0 (paretoWeightMeasure τ) q t < 1 := by
  rw [paretoF0_eq hτ hq ht.le]
  have hq_pos : 0 < q := by linarith
  have hτ2_pos : 0 < τ - 2 := by linarith
  have hτ2_ne : τ - 2 ≠ 0 := hτ2_pos.ne'
  have hden_pos : 0 < Real.exp t + q - 1 := by
    have := Real.exp_pos t
    linarith
  have hD_pos : 0 < paretoD τ q t := paretoD_pos hτ hq ht.le
  have hD_lt : paretoD τ q t < 1 / ((Real.exp t + q - 1) * (τ - 2)) :=
    paretoD_lt_inv hτ hq ht
  refine ⟨?_, ?_⟩
  · have hmul : q * (τ - 2) * paretoD τ q t < q / (Real.exp t + q - 1) := by
      calc
        q * (τ - 2) * paretoD τ q t
          < q * (τ - 2) * (1 / ((Real.exp t + q - 1) * (τ - 2))) := by gcongr
        _ = q / (Real.exp t + q - 1) := by field_simp
    linarith
  · have hprod_pos : 0 < q * (τ - 2) * paretoD τ q t := by positivity
    linarith

/-- Non-strict lower and strict upper bounds for $\mathcal{F}_0(t)$ on $t \ge 0$, with equality in
the lower bound at $t = 0$. -/
theorem paretoF0_bounds_nonneg {τ q t : ℝ} (hτ : 2 < τ) (hq : 2 < q) (ht : 0 ≤ t) :
    1 - q / (Real.exp t + q - 1) ≤ annealedF0 (paretoWeightMeasure τ) q t ∧
      annealedF0 (paretoWeightMeasure τ) q t < 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp only [Real.exp_zero, annealedF0_zero]
    have hq0 : q ≠ 0 := by linarith
    have h1 : (1 : ℝ) + q - 1 = q := by ring
    rw [h1, div_self hq0, sub_self]
    exact ⟨le_rfl, zero_lt_one⟩
  · exact ⟨(paretoF0_bounds_pos hτ hq hpos).1.le, (paretoF0_bounds_pos hτ hq hpos).2⟩

/-- Boundary counterexample on genuine Pareto parameters ($\tau = 4, q = 3, t = 0$) to the strict
lower bound in `\ref{e88}` of `arXiv:2508.21409v3`: at $t = 0$, both sides equal $0$. -/
theorem erratum_e88_boundary_counterexample :
    ¬ (1 - 3 / (Real.exp 0 + 3 - 1) < annealedF0 (paretoWeightMeasure 4) 3 0) := by
  simp only [Real.exp_zero, annealedF0_zero]
  norm_num

/-! ### Counterexample to the Misprinted Coefficient in Appendix B (`\ref{b3}`) -/

/-- Counterexample on genuine Pareto parameters ($\tau = 4, q = 3, t = 1$) to the restated formula
for $\mathcal{K}(t)$ in Appendix B (`\ref{b3}`, line 1163 of `arXiv:2508.21409v3`), where the
coefficient of $t$ is written $\frac{1}{\tau - 2} - \frac{q + 1}{2q}$ instead of the correct
$\frac{1}{\tau - 1} - \frac{q + 1}{2q}$ from `\ref{e16}` (off by $\frac{t}{(\tau - 1)(\tau - 2)}
= \frac{1}{6}$ at $\tau = 4, t = 1$). -/
theorem erratum_b3_counterexample :
    annealedK (paretoWeightMeasure 4) 3 1 ≠
      ((4 - 2) / (4 - 1)) * Real.log ((Real.exp 1 + 3 - 1) / 3) +
        (1 / (4 - 2) - (3 + 1) / (2 * 3)) * 1 +
        ((4 - 2) * (4 - 3) / (2 * (4 - 1))) * (3 - 1) * 1 * paretoD 4 3 1 := by
  rw [paretoK_eq (by norm_num) (by norm_num) zero_le_one]
  intro h
  linarith

end Papers.arxiv_2508_21409
