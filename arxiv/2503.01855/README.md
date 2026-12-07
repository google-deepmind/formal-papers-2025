# Function-Coherent Gambles (`arXiv:2503.01855v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source `wheeler28.tex` of Gregory Wheeler, *"Function-coherent gambles"* (`arXiv:2503.01855v2`).

### 1. Section 4, Theorem 4.1 (lines 182–197): Single-Functional Representation for General Locally Convex `V`

- **Source statement**: Section 4 introduces $X$ as a real vector space of gambles, $V$ as an arbitrary locally convex, Hausdorff topological vector space of utilities or valuations, and $u : X \to V$ as a strictly increasing, continuous bijection onto its convex image with $u(0) = 0$. Under function-coherence (F1)–(F3) and regularity conditions (R1) ($U(\mathbb{D})$ closed) and (R2) ($U(\mathbb{D})$ has nonempty interior in $V$), Theorem 4.1 asserts that there exists a single continuous linear functional $\ell : V \to \mathbb{R}$, unique up to positive scaling, such that
  $$f \in \mathbb{D} \iff \ell(u(f)) \ge 0.$$
- **Note**: When $\dim V \ge 2$, the closed half-space $\{v \in V : \ell(v) \ge 0\}$ of a single nonzero linear functional $\ell : V \to \mathbb{R}$ contains a hyperplane $\ker \ell$ and cannot coincide with a pointed cone such as the nonnegative quadrant $[0, \infty)^2 \subseteq \mathbb{R}^2$. Specifically, taking $X = V = \mathbb{R}^2$, $u = \mathrm{id}$, and $\mathbb{D} = [0, \infty)^2$ satisfies all standing and local assumptions (F1)–(F3), (F3a)–(F3b), and (R1)–(R2), yet no continuous linear functional $\ell : \mathbb{R}^2 \to \mathbb{R}$ satisfies $f \in \mathbb{D} \iff \ell(u(f)) \ge 0$.
- **Lean counterexample & amended theorems** (in [`Papers/arxiv_2503_01855/Representation.lean`](Papers/arxiv_2503_01855/Representation.lean)):
  - Counterexample: `Papers.arxiv_2503_01855.not_exists_single_functional_repr_prod_real` (building on `ConvexCone.not_eq_nonneg_halfSpace_positive_prod_real`).
  - General locally convex separation & multi-functional characterization: `Papers.arxiv_2503_01855.exists_separating_functional_of_notMem` and `Papers.arxiv_2503_01855.mem_iff_forall_supporting_functional` show that every $f_0 \notin \mathbb{D}$ is separated from $\mathbb{D}$ by some continuous linear functional $\ell : V \to \mathbb{R}$ nonnegative on $U(\mathbb{D})$, and $f \in \mathbb{D}$ holds iff $\ell(u(f)) \ge 0$ for all such $\ell$.
  - Single-functional representation & positive-scaling uniqueness: `Papers.arxiv_2503_01855.exists_unique_pos_smul_functional_of_halfSpace` and `Papers.arxiv_2503_01855.exists_unique_pos_smul_functional_real` establish existence and uniqueness up to a strictly positive scalar factor $c > 0$ (under the sharp non-universality condition $\exists f_0 \notin \mathbb{D}$, without requiring surjectivity of $u$ onto $V$) when $U(\mathbb{D})$ is a closed homogeneous half-space and in the scalar utility setting $V = \mathbb{R}$.

### 2. Section 6.4, Example 6.4 (lines 583–587): Numerical Value of $v(15, 1)$ under Natural Logarithm

- **Source statement**: In Example 6.4 (Magnitude Effect, lines 578–592), using $D_S(t, x) = e^{-t / \log(x)}$ and $u(x) = x$, Choice A compares $\$10$ at $t = 0$ against $\$15$ at $t = 1$ and reports $v(15, 1) = 15 \cdot e^{-1/\log(15)} \approx 8.62 < 10 = v(10, 0)$.
- **Note**: Under the natural logarithm $\log$ used throughout the paper, $\log(15) \approx 2.70805 > 2.5$, so $-1 / \log(15) > -2/5$ and $e^{-1/\log(15)} > 2/3$. Consequently,
  $$v(15, 1) = 15 \cdot e^{-1/\log(15)} > 15 \cdot \frac{2}{3} = 10 = v(10, 0)$$
  (numerically $v(15, 1) \approx 10.369 > 10$), whereas Choice B satisfies $v(1000, 0) = 1000 < 1500 \cdot e^{-1/\log(1500)} = v(1500, 1)$. For smaller rewards such as $\$3$ at $t = 0$ versus $\$4.50$ at $t = 1$, $\log(4.5) < 2$ gives $v(4.5, 1) = 4.5 \cdot e^{-1/\log(4.5)} < 3 = v(3, 0)$, exhibiting the magnitude-effect preference reversal.
- **Lean verification** (in [`Papers/arxiv_2503_01855/Discounting.lean`](Papers/arxiv_2503_01855/Discounting.lean)):
  - `Papers.arxiv_2503_01855.example_scaleDependent_magnitude_effect` proves the exact inequalities $1000 < 1500 \cdot e^{-1/\log(1500)}$, $4.5 \cdot e^{-1/\log(4.5)} < 3$, and $10 < 15 \cdot e^{-1/\log(15)}$.

### 3. Section 3, Propositions 3.1 and 3.4 (lines 150–158, 169–172): Explicit Side Conditions

- **Proposition 3.1 (Non-Triviality, `wheeler28.tex:150-158`)**: The source paper states non-triviality under (F1) and (F2) immediately after defining acceptance via $\mathbb{D} = \{f \in X : u(f) \ge 0\}$ and $u(0) = 0$ (`wheeler28.tex:150`), since (F1)–(F2) alone admit $\mathbb{D} = \emptyset$. The formalization in [`Papers/arxiv_2503_01855/Defs.lean`](Papers/arxiv_2503_01855/Defs.lean) records both the direct consequences of $\mathbb{D} = \mathrm{acceptanceSet}(u)$ under `StrictMono u` and `u 0 = 0` (`zero_mem_acceptanceSet`, `notMem_acceptanceSet_of_lt_zero`, `mem_acceptanceSet_of_nonneg`, `isFunctionCoherent_acceptanceSet`), and upward closure for general (F1)–(F2) sets.
- **Proposition 3.4 (Transform Invariance, `wheeler28.tex:169-172`)**: `Papers.arxiv_2503_01855.acceptanceSet_comp_strictMono` explicitly assumes `[LinearOrder V]`, matching the scalar-valued setting $V = \mathbb{R}$ of Section 3 (`wheeler28.tex:131`). This linear-order hypothesis is mathematically necessary for a merely `StrictMono` map $\phi$ with $\phi(0) = 0$: on a non-linear partial order such as $\mathbb{R}^2$, $\phi(x, y) = x + y$ is strictly increasing with $\phi(0, 0) = 0$, yet $0 \le \phi(u(f))$ does not imply $0 \le u(f)$.

## Source & Attribution

- **Title**: *Function-coherent gambles*
- **Author(s)**: Gregory Wheeler
- **Copyright**: Copyright © 2025 Gregory Wheeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01855 (`arXiv:2503.01855v2`); arXiv econ.TH (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, axioms, propositions, representation theorems, risk-measure connections, and intertemporal discounting models and examples from the compiled source (`wheeler28.tex`, `arXiv:2503.01855v2`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Two mathematical discrepancies identified during formalization (the dimension/half-space condition in Theorem 4.1 of Section 4, and the numerical approximation of $15 e^{-1/\log 15}$ in Example 6.4 of Section 6.4) are documented with compiling counterexamples and sharpened statements in `## Formalization Notes`.

## Module Overview

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Definition 2.1) | [`Papers/arxiv_2503_01855/Defs.lean`](Papers/arxiv_2503_01855/Defs.lean) | `IsDesirableCoherent`, `conicHull`, `linearUtility`, `baselineDiscountedUtility`, `wealthDiscountedUtility` |
| Section 3 (Function-Coherent Gambles, Propositions 3.1–3.4) | [`Papers/arxiv_2503_01855/Defs.lean`](Papers/arxiv_2503_01855/Defs.lean) | `IsFunctionCoherent`, `AdmissibleUtility`, `acceptanceSet`, `transformedSet`, `isFunctionCoherent_acceptanceSet`, `IsFunctionCoherent.upward_closed`, `IsFunctionCoherent.transformedConvexCone`, `acceptanceSet_comp_strictMono`, `isFunctionCoherent_and_admissible_expTransformBool` |
| Section 4 (Representation, Theorems 4.1–4.2) | [`Papers/arxiv_2503_01855/Representation.lean`](Papers/arxiv_2503_01855/Representation.lean) | `RegularityConditions`, `exists_separating_functional_of_notMem`, `mem_iff_forall_supporting_functional`, `exists_unique_pos_smul_functional_of_halfSpace`, `exists_unique_pos_smul_functional_real`, `not_exists_single_functional_repr_prod_real`, `isClosed_acceptanceSet`, `mem_acceptanceSet_of_tendsto` |
| Section 5 (Representation and Risk Measures, Example 5.1) | [`Papers/arxiv_2503_01855/Representation.lean`](Papers/arxiv_2503_01855/Representation.lean) | `riskFunctional`, `riskFunctional_mono`, `riskFunctional_concaveOn`, `isConvexRiskMeasure_neg_riskFunctional`, `exists_ordering_divergence_same_functional`, `exists_pos_smul_of_riskFunctional_nonneg_iff`, `riskFunctional_order_invariant_of_pos_smul`, `logRiskFunctional2D` |
| Section 6 (Function-Coherent Discounting, Examples 6.1–6.6, Remark 6.1) | [`Papers/arxiv_2503_01855/Discounting.lean`](Papers/arxiv_2503_01855/Discounting.lean) | `effectiveUtility`, `IsTimeTranslationInvariant`, `exponentialDiscount`, `hyperbolicDiscount`, `quasiHyperbolicDiscount`, `quasiHyperbolicPiecewiseFunctional_nonneg_iff`, `generalizedHyperbolicDiscount`, `scaleDependentDiscount`, `hasDerivAt_scaleDependentEffectiveReward`, `strictMonoOn_scaleDependentEffectiveReward_of_deriv_pos`, `stateDependentDiscount`, `hybridDiscount` |
