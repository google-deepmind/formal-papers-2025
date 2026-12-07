# On the Spectral Expansion of Monotone Subsets of the Hypercube (`arXiv:2505.02685v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Spectral Expansion of Monotone Subsets of the Hypercube*
- **Author(s)**: Yumou Fei, Renato Ferreira Pinto Jr.
- **Copyright**: Copyright © 2025–2026 Yumou Fei, Renato Ferreira Pinto Jr. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02685 (`arXiv:2505.02685v2`, submitted 2026-07-03, updated 2026-07-07); arXiv math.PR, math.CO (2025; v2 updated 2026-07-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every formalizable compiled definition, lemma, proposition, and
corollary of `arXiv:2505.02685v2` (submitted 2026-07-03, updated 2026-07-07) in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
additional axioms. All declarations live inside `namespace Papers.arxiv_2505_02685` and are
re-exported from `Papers/arxiv_2505_02685.lean`.

In addition to the main proof chain, the formalization verifies the sharp discrete equality witness
on $\{0, 2, 3\}^2$ (Section 2 Example), exact lower-bound tightness on the full hypercube $H_n$
and constant-factor upper-bound tightness on the monotone top-star family (Section 1.4 Remark), and
exact equality for both the approximate FKG inequality and the robust Poincaré inequality on the
proper monotone subset $A_2 = \{01, 10, 11\} \subset \{0, 1\}^2$. Introductory expository examples
(`Subcube`, `Middle slice bridge`, and Ding–Mossel's `Example 1.3`) and the open `Question 1.1` of
Ding–Mossel are not formalized, as none of the paper's theorems depend on them.

## Main Theorems

- **Robust Poincaré inequality** (`subsetVar_le_inv_one_sub_sqrt_mul_censoredEnergy`): for every
  nonempty monotone upper set $A \subseteq \{0, 1\}^n$ and every $f : A \to \mathbb{R}$,
  $$\mathrm{Var}_A[f] \le \frac{1}{1 - \sqrt{1 - \mu(A)}} \cdot \mathcal{E}_A(f).$$
- **Mixing-time upper bound** (`censoredMixingTime_le`): for every nonempty monotone upper set
  $A \subseteq \{0, 1\}^n$, the lazy hypercube random walk censored to $A$ satisfies
  $$t_{\mathrm{mix}} \le \frac{2n}{\mu(A)} \log(4 \cdot 2^n \mu(A)),$$
  which also recovers Ding–Mossel's bound (`censoredMixingTime_le_ding_mossel`).
- **Approximate FKG inequality** (`neg_sqrt_one_sub_mul_variance_le_covariance`,
  `neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio`): for $X, Y \in L^2(P)$ satisfying
  $P(X \ge a, Y \ge b) \ge c\,P(X \ge a)\,P(Y \ge b)$ for all $a, b \in \mathbb{R}$,
  $\mathrm{Cov}(X, Y) \ge -\sqrt{(1 - c)\,\mathrm{Var}(X)\,\mathrm{Var}(Y)}$; consequently
  $\delta(A) \ge -\sqrt{1 - \mu(A)}$ for every monotone upper set $A \subseteq \{0, 1\}^n$ with
  $|A| \ge 2$.
- **Directed $L^2$-Poincaré inequality on the hypercube** (`dynSpectralGap_directedHypercube`,
  `norm_sub_monotoneEquilibrium_sq_le_upwardEnergy`, `distToMono_sq_le_upwardEnergy`):
  $\lambda^-(H_n) = 1$ for $n > 0$ and
  $\mathrm{dist}_2^{\mathrm{mono}}(f)^2 \le \|f - P_\infty f\|_2^2 \le \mathcal{E}^-(f)$ for all
  $f : \{0, 1\}^n \to \mathbb{R}$.
- **Two-sided characterization of the censored spectral gap**
  (`one_add_approxFKGRatio_mul_subsetVar_le_censoredEnergy`,
  `exists_not_isConstOnSubset_censoredEnergy_le`, `censoredSpectralGap_bounds_by_approxFKGRatio`):
  for every monotone upper set $A \subseteq \{0, 1\}^n$ with $|A| \ge 2$,
  $$\frac{1 + \delta(A)}{n} \le \gamma(H_A) \le 1 + \delta(A).$$

## Module Structure & Section Correspondence

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1, 3, 4 | Hypercube density $\mu(A)$, uniform subset moments, $\mathcal{E}_A$, $\gamma(H_A)$, $\mathrm{dist}_2^{\mathrm{mono}}$, $\mathcal{E}^-$, $\rho$, $\delta(A)$, and uniform Hilbert space `UniformL2` |
| `CensoredWalk.lean` | Section 1 | Transition matrix $P_A$, reversibility, laziness, primitivity, spectral-gap equivalences, and mixing-time bridge |
| `FKGKernel.lean` | Subsections 2.1–2.3 | Tail push-forward $\alpha, \beta$, reverse measure $\lambda^{\mathsf{R}}$, kernel $K_c$, auxiliary functions $h, q$, and $K_c(\alpha, \beta)^2 \le K_0(\alpha, \alpha^{\mathsf{R}}) K_0(\beta, \beta^{\mathsf{R}})$ |
| `ApproximateFKG.lean` | Section 2 | Hoeffding covariance identity, general approximate FKG covariance inequality, and sharp $\{0, 2, 3\}^2$ grid witness |
| `MonotoneFKG.lean` | Sections 1.3, 2 | Harris–Kleitman $\{0, 1\}$-valued bound, approximate FKG ratio inequality $\delta(A) \ge -\sqrt{1 - \mu(A)}$, and full-cube FKG |
| `DomainExtension.lean` | Section 3, Subsection 6.2 | Extension $T[f]$, energy decomposition, forward/reverse monotonicity-distance comparisons, three-function correlation bound, and affine distance $\tau(f, g)$ |
| `DirectedSpectral.lean` | Section 4, Subsection 6.1, Appendix A | Directed Laplacian, Dirichlet energy, $C^1$/convexity/gradient, global heat flow, monotone equilibrium, dynamical spectral gap, directed and reverse directed Poincaré inequalities, and exponential-decay integral lemma |
| `HypercubeSpectralGap.lean` | Section 5, Subsection 6.1, Appendix A | Coordinate decomposition of $\mathcal{L}^-_{H_n}$, four-point positive-part lemma, positive correlation of coordinate Laplacians, $\lambda^-(H_n) = 1$, and forward/reverse directed Poincaré on $H_n$ |
| `MainTheorems.lean` | Sections 1, 3.3, 6.2 | Lower/upper spectral-gap bounds via $\delta(A)$, robust Poincaré inequality, mixing-time bounds, and Ding–Mossel corollary |
| `Sharpness.lean` | Section 1.4 Remark | Exact $\gamma(H_n) = 1/n$, monotone top-star family tightness, and exact equality on $A_2 = \{01, 10, 11\}$ |
