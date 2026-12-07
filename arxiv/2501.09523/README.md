# Formalization of `arXiv:2501.09523v2`: *Rates of ($T$-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Subsection 3.1, because Mathlib's `Filter.liminf` on the conditionally complete order `ℝ` defaults to `0` on sequences that diverge to $+\infty$, the qualitative converse `exists_isLiminfModulus_iff_liminf_eq_zero` includes the standard coboundedness guard `Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a` (satisfied automatically whenever $(a_n)$ is bounded above, while the forward implication `liminf_eq_zero_of_isLiminfModulus` requires only nonnegativity).
- In Subsection 3.2 (`\eqref{Mabn-Mrn-upper-bounds-series}`, line 465), the display equation writes $\sum_{n=0}^\infty r_n \le M_r$ as shorthand for the norm-series bound $\sum_{n=0}^\infty \|r_n\| \le M_r$ introduced in `(C3)` and line 473; Lean statements use `∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ)`.
- All Hilbert-space corollaries and examples (`rates_genKM_innerProductSpace`, `rates_inexactKM_innerProductSpace`, `rates_krasnoselskiiMann_innerProductSpace`, `rates_example1_innerProductSpace`, `rates_example2_innerProductSpace`) hold for arbitrary real inner product spaces `[InnerProductSpace ℝ X]` without requiring completeness.

## Source & Attribution

- **Title**: *Rates of ($T$-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration*
- **Author(s)**: Paulo Firmino, Laurențiu Leuștean (Paulo Firmino, Laurentiu Leustean)
- **Copyright**: Copyright © 2025 Paulo Firmino, Laurențiu Leuștean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09523 (`arXiv:2501.09523v2`, submitted 2025-01-16; `arXiv math.OC (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_09523.lean` and `Papers/arxiv_2501_09523/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, lemmas, propositions, theorems, corollaries, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, intermediate lemma, proposition, theorem, claim, corollary, and proof in Sections 1–6 of `arXiv:2501.09523v2` is formalized and proved in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Generalized Krasnoselskii–Mann-type iteration & uniform convexity estimates (`Iterates.lean`)**: $T$-asymptotic regularity and quantitative rates (Section 1), the iteration $x_{n+1} = \alpha_n x_n + \beta_n T(x_n) + r_n$ and upper-bound sequence $K_{z,n}$ with fundamental distance, step-displacement, and fixed-point residual inequalities (Section 2), moduli of uniform convexity bridged to `UniformConvexSpace` and `TauCeti.modulusOfConvexity`, the Hilbert-space modulus $\eta(\varepsilon) = \varepsilon^2 / 8$ on any real inner product space, scaled convex-combination contraction, and both basic and monotone-factorized uniform-convexity descent bounds (Subsection 2.1).
- **Quantitative series lemmas & modulus of liminf (`QuantitativeLemmas.lean`)**: partial-sum and infinite-sum upper bounds and term convergence rate $\varphi(k) + 1$ for nonnegative series with a Cauchy modulus, lower bound $\theta(n) \ge n$ for divergence rates of series in $[0, 1)$, Cauchy moduli for positive integer linear combinations, the modulus of liminf `IsLiminfModulus` and its equivalence with `Filter.liminf`, and the convergence-rate lemma for perturbed recurrences $a_{n+1} \le a_n + b_n$ (Section 3 and Subsection 3.1).
- **Uniform iterate bounds & residual moduli of liminf (`LiminfModulus.lean`)**: uniform iterate bounds $\|x_n - z\| \le \|x - z\| + M_{\alpha,\beta}\|z\| + M_r \le M_0$ and $\|x_n\| \le M$ under `(C1)` and `(C3)` (Subsection 3.2 and Section 6), the auxiliary combinators $\Omega$, $\tilde{\Omega}$, and Hilbert polynomial $\tilde{\Omega}$, and the moduli of liminf $\Delta(k, L) = \sigma_2(\Omega(k) + L)$ and $\tilde{\Delta}(k, L) = \sigma_2(\tilde{\Omega}(k) + L)$ for $(\|x_n - T(x_n)\|)$ (Subsection 6.1).
- **Main uniform rate theorems & corollaries (`MainResults.lean`)**: the main uniform rates $\Phi$ of $T$-asymptotic regularity and $\Psi$ of asymptotic regularity in uniformly convex normed spaces (`rates_genKM`), the monotone-factorized refinement $\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ (`rates_genKM_special`), the Hilbert/inner-product-space corollary (`rates_genKM_innerProductSpace`), and specializations to the error-free ($r_n = 0$), inexact Krasnoselskii–Mann ($\alpha_n = 1 - \beta_n$), classical Krasnoselskii–Mann ($\alpha_n = 1 - \beta_n, r_n = 0$), and anchor-perturbed ($r_n = (1 - \alpha_n - \beta_n) u$) iterations (Section 4 and Subsection 6.2).
- **Concrete parameter regimes & infinite-dimensional Hilbert witnesses (`Examples.lean`)**: Cauchy moduli and infinite-sum bounds for shifted inverse-square series $\sum_{n=0}^\infty t / (n + L)^2$, full uniform and quadratic Hilbert-space rates for Example 1 ($\alpha_n = 1 - \lambda, \beta_n = \lambda, r_n = (n + L)^{-2} r^*$ and its $r^* = 0$ specialization) and Example 2 ($\alpha_n = \lambda, \beta_n = 1 - \lambda - (n + J)^{-2}, r_n = (n + L)^{-2} r^*$), together with closed-form instantiations on $\ell^2(\mathbb{N})$ for the nonexpansive reflection $T(v) = -v$ whose unaveraged Picard iterates fail asymptotic regularity (Section 5).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1, §2, §2.1 (`\eqref{def-gen-KM}`, `\eqref{ineq-xn+1-z-xn-z}`–`\eqref{ineq-xnp1-Txnp1}`) | ($T$-)asymptotic regularity predicates, generalized Krasnoselskii–Mann iteration & $K_{z,n}$, uniform-convexity moduli, Hilbert modulus $\varepsilon^2/8$, convex-combination & iterate descent bounds | [`Iterates.lean`](Papers/arxiv_2501_09523/Iterates.lean) |
| §3, §3.1, §3.2 (`\label{lemma-series-conv-upper-bound}`, `\eqref{Mabn-Mrn-upper-bounds-series-used}`) | Series upper bounds & term convergence rates, divergence-rate bound $\theta(n) \ge n$, integer linear-combination Cauchy moduli, `IsLiminfModulus` & perturbed recurrence rate | [`QuantitativeLemmas.lean`](Papers/arxiv_2501_09523/QuantitativeLemmas.lean) |
| §3.2, §6, §6.1 | Uniform iterate bounds $M_0, M$, combinators $\Omega, \tilde{\Omega}$, and moduli of liminf $\Delta, \tilde{\Delta}$ for $(\|x_n - T(x_n)\|)$ | [`LiminfModulus.lean`](Papers/arxiv_2501_09523/LiminfModulus.lean) |
| §4, §6.2 (`\label{main-thm-T-as-reg}`, `\label{main-thm-T-as-reg-cor-rn0}`–`\label{main-thm-T-as-reg-cor-1-alphan-betan-u}`) | Main uniform rate theorem, monotone-factorized refinement, inner-product/Hilbert corollary, error-free, inexact, classical Mann, and anchor corollaries | [`MainResults.lean`](Papers/arxiv_2501_09523/MainResults.lean) |
| §5, §5.1, §5.2 | Shifted inverse-square Cauchy moduli & bounds, Example 1 & Example 2 general and quadratic Hilbert rates, $\ell^2(\mathbb{N})$ reflection witnesses | [`Examples.lean`](Papers/arxiv_2501_09523/Examples.lean) |
| Umbrella re-export | Re-exports all five modules under `namespace Papers.arxiv_2501_09523` | [`Papers/arxiv_2501_09523.lean`](Papers/arxiv_2501_09523/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_09523'
lake exe axioms --module 'Papers.arxiv_2501_09523'
```
