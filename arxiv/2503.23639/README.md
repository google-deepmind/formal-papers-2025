# Formalization of *The Gronwall Inequality* (`arXiv:2503.23639v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Gronwall Inequality*
- **Author(s)**: Ralph Howard (Department of Mathematics, University of South Carolina)
- **Copyright**: Copyright © 2025 Ralph Howard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23639 (`arXiv:2503.23639v1` / `arXiv:2503.23639`, March 31, 2025); arXiv math.FA (2025); MSC 34A12, 34A34
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, remark, proof mechanism, and corollary in `arXiv:2503.23639v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven conjectures, zero external axiomatizations, and zero omitted sections.

In addition, the main comparison theorems generalize Howard's Banach-space open-convex hypotheses to arbitrary subsets $U \subseteq X$ of any real normed vector space $X$, arbitrary signed Lipschitz constants $C \in \mathbb{R}$, and vector fields $f, g$ without joint continuity assumptions, while preserving exact conclusion strength. Both Howard's $C^1$ absolute-continuity / Fundamental Theorem of Calculus integrating-factor proof and a direct right-derivative Dini-slope argument are formalized, alongside an exact ray-equality sharpness theorem and a concrete infinite-dimensional Banach-space witness on $\mathbb{N} \to_b \mathbb{R}$.

## Section-to-Module Mapping

| Source section | Informal content | Lean module |
|:--- |:--- |:--- |
| Section 1 (`main.tex:104–124`) | Historical and motivational overview (no formal statements) | — |
| Section 2 (`main.tex:125–242`) | Two-ODE Gronwall inequality, uniform discrepancy remark, non-Lipschitz comparison via nearby Lipschitz equations, integrating-factor proof lemmas, and homogeneous Gronwall corollary | `Papers/arxiv_2503_23639/GronwallInequality.lean` |
| Paper umbrella | Public re-export of all paper declarations | `Papers/arxiv_2503_23639.lean` |

## Main Declarations (`namespace Papers.arxiv_2503_23639`)

- **Two-ODE Gronwall Inequality (Theorem 2.1, Eq. (2.5))**:
  - `gronwall_inequality`: proves
    $$\|y(t) - z(t)\| \le e^{C|t - a|}\|y_0 - z_0\| + e^{C|t - a|} \int_a^t e^{-C|s - a|} \phi(s)\,\mathrm{d}s$$
    on $[a, b]$ for within-interval solutions $y, z : \mathbb{R} \to X$ in $U \subseteq X$ when $g(t, \cdot)$ is $C$-Lipschitz on $U$ and $\|f(t, y(t)) - g(t, y(t))\| \le \phi(t)$ for $\phi$ continuous on $[a, b]$.
  - `gronwall_inequality_of_hasDerivAt_Ioo`: companion formulation assuming continuity on $[a, b]$ and differentiability only on the open interior $(a, b)$.
- **Uniform Discrepancy Specialization (Remark 2.2, Eq. (2.6))**:
  - `gronwall_inequality_of_uniform_bound`: deduces the Gronwall estimate from the uniform spatial bound $\|f(t, x) - g(t, x)\| \le \phi(t)$ for all $x \in U$.
- **Non-Lipschitz Comparison via a Nearby Lipschitz ODE (Remark 2.3)**:
  - `gronwall_inequality_same_init`: bounds $\|y(t) - z(t)\| \le e^{C|t - a|} \int_a^t e^{-C|s - a|} \phi(s)\,\mathrm{d}s$ when $y(a) = z(a) = y_0$.
  - `gronwall_inequality_nearby_lipschitz`: bounds the distance between two solutions $y, y_1$ of a possibly non-Lipschitz equation $y' = f(t, y)$ on $U$ by
    $$\|y(t) - y_1(t)\| \le e^{C|t - a|}\|y_0 - y_{1,0}\| + 2e^{C|t - a|} \int_a^t e^{-C|s - a|} \phi(s)\,\mathrm{d}s$$
    without requiring an auxiliary solution of $g$ to remain inside $U$.
  - `gronwall_inequality_nearby_lipschitz_via_aux`: proves the triangle-inequality comparison through an auxiliary trajectory $z$ of $g$ in $U$ under trajectory-wise bounds along $y$ and $y_1$.
  - `existsUnique_aux_and_norm_sub_le_of_global_lipschitz`: connects the comparison on a Banach space $X$ to the unique global-in-space solution `ODE.nonautFlow g a b a y₀`.
- **Integrating-Factor & Curve-Norm Regularity Lemmas (Proof of Theorem 2.1)**:
  - `exists_lipschitzOnWith_norm_of_hasDerivWithinAt`, `absolutelyContinuousOnInterval_norm_of_hasDerivWithinAt`, `ae_differentiableAt_norm_of_hasDerivWithinAt`, `integral_deriv_norm_eq_sub`, `abs_deriv_norm_le_of_hasDerivAt`, `deriv_norm_le_of_hasDerivAt`.
  - `exp_neg_mul_sub_le_integral_iff`, `exp_neg_mul_norm_sub_le_integral_of_continuousOn_deriv`, `exp_neg_mul_norm_sub_le_integral_of_hasDerivWithinAt_right`, `norm_le_exp_mul_add_integral_of_hasDerivWithinAt_right`.
- **Standard Homogeneous Gronwall Inequality (Corollary 2.4, Eq. (2.10))**:
  - `gronwall_inequality_same_ode`: proves $\|y(t) - z(t)\| \le e^{C|t - a|}\|y_0 - z_0\|$ when $f = g$.
  - `eqOn_of_ivp_lipschitz`: uniqueness of solutions on $[a, b]$ when $y(a) = z(a)$.
- **Sharpness & Infinite-Dimensional Banach-Space Witness**:
  - `gronwall_inequality_sharp_equality`: constructs explicit solutions achieving exact equality in the two-ODE Gronwall inequality at every $t \in [a, b]$.
  - `exists_infiniteDimensional_banach_gronwall_witness`: verifies simultaneous satisfiability of all standing and local paper hypotheses on the infinite-dimensional Banach space $\mathbb{N} \to_b \mathbb{R}$, with a proper open convex ball $U$ and a genuinely non-Lipschitz vector field $f$ exhibiting Peano non-uniqueness.
