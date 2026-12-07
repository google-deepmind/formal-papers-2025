# Control of Semilinear Differential Equations with Moving Singularities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Radu Precup, Andrei Stan, and Wei-Shih Du,
*Control of semilinear differential equations with moving singularities*, `arXiv:2505.11531v1`
(DOI: `10.3390/fractalfract9040198`).

## Source & Attribution

- **Title**: *Control of semilinear differential equations with moving singularities*
- **Author(s)**: Radu Precup, Andrei Stan, Wei-Shih Du
- **Copyright**: Copyright © 2025 Radu Precup, Andrei Stan, Wei-Shih Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11531 (`arXiv:2505.11531v1`); DOI: https://doi.org/10.3390/fractalfract9040198; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, remarks, and analytical examples in Sections 1–3
of `arXiv:2505.11531v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 1**: Standing continuity and local-Lipschitz assumptions `(h1)`–`(h2)` (`MovingSingularityHyp`),
  existence and uniqueness of solutions `u_λ` on `[0, θ(λ))` (Lemma 1.1), equivalence with the Volterra
  integral equation (1.5), and the Arzelà–Ascoli, subsequence-convergence, and continuous Grönwall
  principles (Theorems 1.2–1.4).
- **Section 2**: Bielecki weighted norms and uniform convergence of `u_{λ_k}` to `u_{λ*}` on compact
  subintervals `[0, θ(λ*) - ε]` (Lemma 2.1), continuous positive Grönwall bounds `τ_ε` on the cut-off
  domain `B_ε = {λ > 0 : θ(λ) ≥ 2ε}` (Lemma 2.2), continuity of truncated integrals
  `ξ(λ) = ∫_0^{θ(λ) - ε} u_λ(s) ds` on `B_ε` (Theorem 2.3), growth conditions `(h3)` and `(h3')`
  (`SubcriticalSingularityHyp`, `SingularityGrowthHyp`), small-tail bounds near `θ(λ_k)`
  (Lemma 2.4), integrability of `u_λ` on `[0, θ(λ))` and continuity of the control functional
  `φ(λ) = ∫_0^{θ(λ)} u_λ(s) ds` on `(0, ∞)` (Theorem 2.5), and intermediate-value controllability
  from lower and upper control values (Theorem 2.6).
- **Section 3**: Convergence of the bisection algorithm for `φ(λ) = p` (`p ∈ ℝ`, Theorem 3.1) and
  the `L^q` control functional extension `φ̃(λ) = (∫_0^{θ(λ)} |u_λ(s)|^q ds)^{1/q}` (`1 ≤ q`,
  Remark 3.1).
- **Examples**: Explicit closed-form solution `u_λ(t) = 1 / (λ - t)` and non-integrability on
  `[0, λ)` for Example A (`u'(t) = u(t) / (λ - t)`), explicit solution `u_λ(t) = (λ - t)^{-1/λ}`
  and blow-up `lim_{λ → 1⁺} φ(λ) = +∞` for Remark 1.1
  (`u'(t) = 1 / (λ (λ - t)^{1/λ + 1})`), and explicit solution `u_λ(t) = (λ - t)^{-1/a}`,
  control functional `φ(λ) = (a / (a - 1)) λ^{(a - 1)/a}`, and exact target control `λ* = 2^{3/2}`
  for `φ(λ*) = 3` in Example B (`u'(t) = u(t) / (a (λ - t))`, `a = 3, p = 3`).

Section 4 of `arXiv:2505.11531v1` consists solely of informal future-work discussion regarding
Caputo fractional differential equations without theorem statements or proofs and is omitted.

## Module & Statement Mapping

| Source (`arXiv:2505.11531v1`) | Lean Module | Main Declarations |
| --- | --- | --- |
| Hypotheses `(h1)`–`(h2)` | `Papers/arxiv_2505_11531/Defs.lean` | `MovingSingularityHyp` |
| Lemma 1.1 & Eq. (1.5) | `Papers/arxiv_2505_11531/Defs.lean` | `IsSingularIVPSol`, `exists_isSingularIVPSol`, `singularIVPSol`, `singularIVPSol_integral_eq` |
| Theorems 1.2–1.4 | `Papers/arxiv_2505_11531/Defs.lean` | `arzela_ascoli_subseq_of_uniformBounded_equicontinuous`, `tendsto_of_subseq_tendsto`, `gronwall_ineq_continuous` |
| Example A & Remark 1.1 | `Papers/arxiv_2505_11531/Examples.lean` | `exampleA_sol_eq`, `exampleA_not_integrableOn`, `remark1_sol_eq`, `remark1_tendsto_atTop` |
| Lemma 2.1 | `Papers/arxiv_2505_11531/Convergence.lean` | `bieleckiNorm`, `tendstoUniformlyOn_singularIVPSol` |
| Lemma 2.2 | `Papers/arxiv_2505_11531/Convergence.lean` | `cutoffDomain`, `exists_continuousOn_bound_singularIVPSol` |
| Theorem 2.3 | `Papers/arxiv_2505_11531/Convergence.lean` | `continuousOn_cutoffIntegral` |
| Hypotheses `(h3)`–`(h3')` | `Papers/arxiv_2505_11531/Defs.lean` | `SubcriticalSingularityHyp`, `SingularityGrowthHyp` |
| Lemma 2.4 | `Papers/arxiv_2505_11531/Controllability.lean` | `exists_delta_abs_tail_integral_lt` |
| Theorem 2.5 | `Papers/arxiv_2505_11531/Controllability.lean` | `singularIntegral`, `controlFunctional`, `integrableOn_singularIVPSol`, `continuousOn_controlFunctional` |
| Theorem 2.6 | `Papers/arxiv_2505_11531/Controllability.lean` | `exists_control_between` |
| Theorem 3.1 | `Papers/arxiv_2505_11531/Controllability.lean` | `bisectionStep`, `bisectionSeq`, `bisectionSeq_converges_to_control` |
| Remark 3.1 | `Papers/arxiv_2505_11531/Controllability.lean` | `lpSingularIntegral`, `lpControlFunctional`, `continuousOn_lpControlFunctional` |
| Example B | `Papers/arxiv_2505_11531/Examples.lean` | `exampleB_sol_eq`, `exampleB_controlFunctional_eq`, `exampleB_numerical_exact_control` |
| Umbrella export | `Papers/arxiv_2505_11531.lean` | Re-exports `Defs`, `Convergence`, `Controllability`, `Examples` |
