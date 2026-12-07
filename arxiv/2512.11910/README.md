# Meromorphic Reduction in Integration (`arXiv:2512.11910v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of M. L. Glasser, *Meromorphic Reduction in Integration*
(`arXiv:2512.11910v1`, `EIMT.tex`).

## Source & Attribution

- **Title**: *Meromorphic Reduction in Integration*
- **Author(s)**: M. L. Glasser
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.11910 (`arXiv:2512.11910v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Glasser establishes an algebraic–analytic integral identity: for any $N \in \mathbb{N}$, arbitrary
real sequences $a_0, \dots, a_{N-1}, b_0, \dots, b_{N-1} \in \mathbb{R}$, and any polynomial
$p \in \mathbb{R}[X]$, the rational transformation
$$u(x) = x - \sum_{k=0}^{N-1} \frac{|a_k|}{x - b_k}$$
reduces (after discarding zero residues and coalescing repeated poles into strictly increasing
distinct poles $b'_0 < \dots < b'_{M-1}$ with positive residues $a'_i > 0$) to a map on
$\mathbb{R} \setminus \{b'_0, \dots, b'_{M-1}\}$ that is strictly increasing on each of the
$M + 1$ open intervals $(-\infty, b'_0), (b'_0, b'_1), \dots, (b'_{M-1}, \infty)$ and maps each
interval diffeomorphically onto $\mathbb{R}$. Summing the $M + 1$ inverse branches $x_j(u)$ via the
characteristic polynomial of degree $M + 1$ and Newton–Girard power-sum recurrences produces a
polynomial $q \in \mathbb{R}[X]$ of the same degree as $p$ such that
$$\int_{\mathbb{R}} p(x) F(u(x))\,dx = \int_{\mathbb{R}} q(x) F(x)\,dx$$
under the single Lebesgue integrability hypothesis
`Integrable (fun x => p.eval x * F (u x))` (and moreover proves the integrability of the reduced
integrand `q(u) F(u)`).

The formalization covers the entire compiled paper:

- **Abstract & Section 1**: Classical Cauchy–Schlömilch identity (Equation (1)) under `Integrable F`
  as well as `Integrable (fun x => F (x - 1/x))`, general polynomial reduction (Equation (2)) with
  `|a_k|` for arbitrary real sequences `a, b : Fin N → ℝ` (no ordering, distinctness, or positivity
  assumption on `a, b`, and no termwise-support integrability restriction), infinite-degree
  analytic reductions on arbitrary open complex neighborhoods `U, V ⊆ ℂ` containing `ℝ` and on `ℂ`
  (`glasser_analytic_reduction_on`, `glasser_analytic_reduction_of_tendstoLocallyUniformly`, and
  `glasser_powerSeries_entire_reduction`) with a concrete exponential witness, and full simple-pole
  Cauchy principal value reductions (`cauchy_schlomilch_pv_of_simplePole`,
  `glasser_polynomial_reduction_pv_of_simplePole`,
  `glasser_polynomial_reduction_abs_pv_of_simplePole`, and
  `glasser_analytic_reduction_pv_of_simplePole`) with non-integrable simple-pole witnesses
  (`nonvacuity_cauchy_schlomilch_pv`, `nonvacuity_glasser_analytic_pv`).
- **Section 2**: Branch calculus on the $n + 1$ open intervals (Equations (3)–(5)), characteristic
  polynomial factorization and Vieta expansion (Equation (6)), Newton–Girard power-sum identities
  for $\tau_1, \dots, \tau_5$ and complex roots (Equations (7)–(8)), general elementary symmetric
  polynomial formulas $\sigma_r(u)$ (Equation (9)), monomial reduction (Equation (10)), and
  explicit evaluations for $m = 0, 1, 2, 3, 4$ (Equations (11)–(14)).
- **Section 3 (Examples 1–3)**:
  - Example 1 (Equations (15)–(18)): exact evaluation $I_1 = \sqrt{\pi}(a - b + 1/2)$ for $0 < b < a$.
  - Example 2 (Equations (19)–(20)): Euler's cotangent series
    $\pi/\tan(\pi x) = 1/x + \sum_{k=1}^\infty (1/(x - k) + 1/(x + k))$, finite-pole truncation
    reduction, exact evaluation $\int_0^\infty x \operatorname{csch}(x)\,dx = \pi^2/4$, proof that
    $x \operatorname{csch}(x - \pi/\tan(\pi x))$ is not Lebesgue-integrable on $(0, \infty)$ due to
    interior simple zeros of $x - \pi/\tan(\pi x)$, full Cauchy principal value reduction (as
    prescribed in Section 1) establishing `HasIntervalCauchyPV` on each period $(k, k + 1)$,
    `HasSum` and partial-sum convergence of the periodwise principal values to $\pi^2/4$, and
    convergence of the finite-truncation excised principal value on $(0, \infty)$ to $\pi^2/4$
    for every $N \in \mathbb{N}$, together with divergence of $\alpha_1$ and $\sum_{k=1}^N k$ and
    second-moment non-integrability for every continuous nonnegative $F$ with $\int F > 0$.
  - Example 3 (Equations (21)–(24)): exact evaluation of $I_3$ for arbitrary real $a$ with
    $a^2 = 2\pi + 9$ together with explicit formulas for $\tau_2, \tau_3, \tau_5, q_4, q_2, q_0$.
- **Conclusion**: Scaled Cauchy–Schlömilch identity $u(x) = ax - b/x$, full pure-pole meromorphic
  reduction theory for $u_1(x) = \sum_{k=1}^n a_k / (x - b_k)$ (Equation (25)) including Boole's
  degree-0 identity and degree-1 reduction, general Letac Cauchy-law pushforward and
  `MeasurePreserving` invariance on `ProbabilityTheory.cauchyMeasure` (Ref. [5]), Lebesgue
  `MeasurePreserving` invariance for `glasserMap` and all its iterates, and the iterated
  Cauchy–Schlömilch Gaussian integral chain for every $k \in \mathbb{N}$ (Equation (26)).

## Module Inventory

- [`Papers/arxiv_2512_11910/Defs.lean`](Papers/arxiv_2512_11910/Defs.lean): Definitions of `glasserMap`, `purePoleMap`,
  `glasserInterval`, `glasserCharPoly`, `glasserRootEsymmPoly`, `glasserPowerSumPoly`,
  `glasserWeightPoly`, and `glasserPolyTransform`.
- [`Papers/arxiv_2512_11910/BranchCalculus.lean`](Papers/arxiv_2512_11910/BranchCalculus.lean): Strict monotonicity on each
  open branch interval, existence and differentiability of the $n + 1$ global inverse branches
  `glasserBranch`, null-set pole excision, and the one-dimensional Jacobian change-of-variables
  decomposition.
- [`Papers/arxiv_2512_11910/PolynomialIdentities.lean`](Papers/arxiv_2512_11910/PolynomialIdentities.lean): Vieta root
  factorization of `glasserCharPoly` and `glasserCharPolyComplex`, general and low-order formulas
  for $\sigma_r(u)$, Newton–Girard power-sum identities for $\tau_1, \dots, \tau_5$, and disproofs
  of the printed slips in Equations (8) and (9).
- [`Papers/arxiv_2512_11910/AlgebraicIdentities.lean`](Papers/arxiv_2512_11910/AlgebraicIdentities.lean): Explicit weight
  polynomials $q_0, \dots, q_4$, degree preservation, pole coalescence for arbitrary `a_k ≥ 0` and
  `b_k ∈ ℝ`, main polynomial/monomial reduction theorems (Equations (10) and (2)), low-degree
  corollaries (Equations (11)–(14)), and Cauchy–Schlömilch identities (Equation (1) and scaled
  variant).
- [`Papers/arxiv_2512_11910/GeneralReduction.lean`](Papers/arxiv_2512_11910/GeneralReduction.lean): Equation (2) with
  `|a_k|` for arbitrary real sequences, degree-4 reduction, non-implication of termwise support
  integrability, disproofs of the printed branch count and sign in Equations (5)–(7), and
  infinite-degree analytic reductions on open complex neighborhoods `U, V ⊆ ℂ` containing `ℝ` and
  entire power-series reductions (Abstract and Section 1) with witness.
- [`Papers/arxiv_2512_11910/CauchyPVReduction.lean`](Papers/arxiv_2512_11910/CauchyPVReduction.lean): General simple-pole
  Cauchy principal value branch-reduction framework (`glasser_pv_of_simplePole`) and
  positive-weight polynomial reduction (`glasser_polynomial_reduction_pv_of_simplePole`).
- [`Papers/arxiv_2512_11910/CauchyPVAnalytic.lean`](Papers/arxiv_2512_11910/CauchyPVAnalytic.lean): Simple-pole Cauchy
  principal value reductions for arbitrary sequences
  (`glasser_polynomial_reduction_abs_pv_of_simplePole`), Equation (1)
  (`cauchy_schlomilch_pv_of_simplePole`), and analytic limits on open complex neighborhoods
  `U, V ⊆ ℂ` containing `ℝ` (`glasser_analytic_reduction_pv_of_simplePole`), plus non-integrable
  simple-pole witnesses using `F(u) = exp(-u^2) / u` (`nonvacuity_cauchy_schlomilch_pv`,
  `nonvacuity_glasser_analytic_pv`).
- [`Papers/arxiv_2512_11910/PurePoleReduction.lean`](Papers/arxiv_2512_11910/PurePoleReduction.lean): Branch calculus,
  characteristic polynomial, Newton–Girard weight polynomials, polynomial/monomial reduction,
  Boole's single-pole identity, degree-1 reduction, and non-vacuity witness for $u_1$ (Equation
  (25)).
- [`Papers/arxiv_2512_11910/Examples.lean`](Papers/arxiv_2512_11910/Examples.lean): Gaussian moment helpers and Example 1
  (Equations (15)–(18)).
- [`Papers/arxiv_2512_11910/ExampleTwo.lean`](Papers/arxiv_2512_11910/ExampleTwo.lean): Euler cotangent partial-fraction
  series, truncated reduction, exact $\int_0^\infty x \operatorname{csch}(x)\,dx = \pi^2/4$
  evaluation, Lebesgue non-integrability of Example 2's integrand on $(0, \infty)$, and coefficient
  / second-moment divergence (Equations (19)–(20)).
- [`Papers/arxiv_2512_11910/ExampleTwoPVHelpers.lean`](Papers/arxiv_2512_11910/ExampleTwoPVHelpers.lean): Periodwise
  branch inversion for $x - \pi/\tan(\pi x)$ on $(k, k + 1)$, unique interior zeros
  `example2Zero k`, and integrability bounds for branch differences against $\operatorname{csch}(u)$.
- [`Papers/arxiv_2512_11910/ExampleTwoPVSeries.lean`](Papers/arxiv_2512_11910/ExampleTwoPVSeries.lean): Termwise
  differentiation of Euler's cotangent series, finite-truncation maps `truncMap` and inverse
  branches `truncBranch`, upper-branch algebraic identities, and remainder bounds.
- [`Papers/arxiv_2512_11910/ExampleTwoPVBranchLimit.lean`](Papers/arxiv_2512_11910/ExampleTwoPVBranchLimit.lean):
  Infinite branch-sum identity `example2_branch_sum_eq` obtained as the $N \to \infty$ limit of the
  finite-truncation upper-branch combinations.
- [`Papers/arxiv_2512_11910/ExampleTwoPVReduction.lean`](Papers/arxiv_2512_11910/ExampleTwoPVReduction.lean): General
  $u$-space Cauchy principal value change-of-variables theorem `tendsto_branch_pv_uSpace` around an
  interior simple zero.
- [`Papers/arxiv_2512_11910/ExampleTwoPV.lean`](Papers/arxiv_2512_11910/ExampleTwoPV.lean): Periodwise
  `HasIntervalCauchyPV` evaluation of Example 2 around `example2Zero k`, `HasSum` and partial-sum
  convergence of the periodwise principal values to $\pi^2/4$, and finite-truncation excised
  Cauchy principal value evaluation `example2_truncated_pv_csch_eq` on $(0, \infty)$
  (Equation (19)).
- [`Papers/arxiv_2512_11910/ExampleThree.lean`](Papers/arxiv_2512_11910/ExampleThree.lean): Example 3 partial-fraction
  identity for $a^2 = 2\pi + 9$, computation of $\tau_2, \tau_3, \tau_5, q_4, q_2, q_0$, exact
  evaluation of $I_3$, disproof of the printed Equation (24), and parameter witness
  (Equations (21)–(24)).
- [`Papers/arxiv_2512_11910/CauchyLawAndIteration.lean`](Papers/arxiv_2512_11910/CauchyLawAndIteration.lean): Strict
  antitonicity of $u_1$, general Letac Cauchy-law pushforward and `MeasurePreserving` invariance on
  `ProbabilityTheory.cauchyMeasure`, Lebesgue `MeasurePreserving` invariance of `glasserMap` and
  its iterates, the iterated Cauchy–Schlömilch Gaussian integral chain for all $k \in \mathbb{N}$,
  disproof of the printed second iterate in Equation (26), and joint non-vacuity witnesses.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Abstract & §1 Analytic Limit (`EIMT.tex:16–19, 35`) | `Papers.arxiv_2512_11910.glasser_analytic_reduction_on`, `Papers.arxiv_2512_11910.glasser_analytic_reduction_of_tendstoLocallyUniformly`, `Papers.arxiv_2512_11910.glasser_powerSeries_entire_reduction`, `Papers.arxiv_2512_11910.glasser_analytic_reduction_pv_of_simplePole`, `Papers.arxiv_2512_11910.nonvacuity_glasser_analytic_reduction`, `Papers.arxiv_2512_11910.nonvacuity_glasser_analytic_pv` | Source: polynomials $p_N, q_N$ converging to analytic $A_1, A_2$ on complex neighborhoods of $\mathbb{R}$, with integrable or simple-pole Cauchy PV integrands. Lean: `TendstoLocallyUniformlyOn` on open `U, V ⊆ ℂ` containing `ℝ` (or `Set.univ` / entire power-series summability), dominated convergence for Lebesgue reduction (`ha : ∀ k, 0 ≤ a k`) or simple-pole `F` (`ha : ∀ k, 0 < a k`, `hb : StrictMono b`) with exterior integrability for PV reduction. | `AnalyticOnNhd ℂ A₁ U`, `AnalyticOnNhd ℂ A₂ V`, and equal Lebesgue integrals (under dominated convergence) or equal $\varepsilon \to 0^+$ excised Cauchy principal values `L` (under simple-pole `F`). | `AnalyticOnNhd`, `TendstoLocallyUniformlyOn`, `glasserPolyTransform`, `glasserWeightPoly`, `glasserBranch`. | Non-vacuous on $A_1(x) = e^x$, $u(x) = x - 1/x$ both for Lebesgue $F(y) = e^{-y^2}$ (`nonvacuity_glasser_analytic_reduction`) and non-integrable simple-pole $F(y) = e^{-y^2}/y$ (`nonvacuity_glasser_analytic_pv`). | FAITHFUL |
| Eq. (1) (`EIMT.tex:32–33`) & Scaled Case (`EIMT.tex:107`) | `Papers.arxiv_2512_11910.cauchy_schlomilch_integral`, `Papers.arxiv_2512_11910.cauchy_schlomilch_integral_of_integrable`, `Papers.arxiv_2512_11910.integrable_comp_glasserMap_iff`, `Papers.arxiv_2512_11910.cauchy_schlomilch_scaled_integral`, `Papers.arxiv_2512_11910.cauchy_schlomilch_pv_of_simplePole`, `Papers.arxiv_2512_11910.nonvacuity_cauchy_schlomilch_pv` | Source: any integrable real-valued function $F$, or simple-pole $F$ in Cauchy PV; scaled case $u = ax - b/x$ ($a > 0, b \ge 0$). Lean: `Integrable F` (equivalently `Integrable (fun x => F (x - 1/x))`), `ha : 0 < a`, `hb : 0 ≤ b`, or simple-pole `F` at `c` integrable outside every $(c - \delta, c + \delta)$. | $\int_{\mathbb{R}} F(x - 1/x)\,dx = \int_{\mathbb{R}} F(x)\,dx$, scaled variant $a^{-1}\int_{\mathbb{R}} F(x)\,dx$, and matching $\varepsilon \to 0^+$ Cauchy principal values for simple-pole $F$ around $r_0, r_1$ and $c$. | `MeasureTheory.Integrable`, `MeasureTheory.integral`, `MeasureTheory.volume` on `ℝ`, `Filter.Tendsto`. | Proves equivalence `Integrable (F ∘ u) ↔ Integrable F`; non-vacuous on $F(x) = e^{-x^2}$ and non-integrable simple-pole $F(x) = e^{-x^2}/x$ (`nonvacuity_cauchy_schlomilch_pv`). | FAITHFUL |
| Eq. (2) (`EIMT.tex:33–35`) | `Papers.arxiv_2512_11910.glasser_polynomial_reduction_abs`, `Papers.arxiv_2512_11910.glasser_polynomial_reduction_abs_full`, `Papers.arxiv_2512_11910.glasser_polynomial_reduction`, `Papers.arxiv_2512_11910.glasser_polynomial_reduction_pv_of_simplePole`, `Papers.arxiv_2512_11910.glasser_polynomial_reduction_abs_pv_of_simplePole`, `Papers.arxiv_2512_11910.glasserPolyTransform_natDegree`, `Papers.arxiv_2512_11910.nonvacuity_glasser_reduction_witness` | Source: arbitrary real sequences $\{a_k\}, \{b_k\}$, $N \in \mathbb{N}$, polynomial $p$, integrable or Cauchy PV simple-pole integrand. Lean: `(N : ℕ) (a b : Fin N → ℝ) (p : Polynomial ℝ)` with either `Integrable (fun x => p.eval x * F (glasserMap N (fun k => |a k|) b x))` or simple-pole `F` integrable outside `{x \| δ ≤ \|u(x) - c\|}` for all $\delta > 0$. | $\int_{\mathbb{R}} p(x) F(u(x))\,dx = \int_{\mathbb{R}} q(u) F(u)\,du$, `Integrable (fun u => q.eval u * F u)`, `q.natDegree = p.natDegree`, and, for the full regular preimage set $S = \{x \in \mathbb{R} \mid (\forall k,\, a_k \ne 0 \implies x \ne b_k) \land u(x) = c\}$, explicit `IntegrableOn` on both the excised $x$- and $u$-domains for every $\varepsilon > 0$ with matching $\varepsilon \to 0^+$ Cauchy principal values around $S$ and $c$. | `glasserMap`, `glasserPolyTransform`, `Polynomial ℝ`, `MeasureTheory.Integrable`, `Filter.Tendsto`. | Coalesces repeated poles and drops zero residues; `integrable_poly_mul_not_forall_support` verifies why single-integrand integrability is strictly sharper than termwise support integrability; joint non-vacuity witness proved. | FAITHFUL |
| Eq. (3) (`EIMT.tex:39–42`) | `Papers.arxiv_2512_11910.glasserMap`, `Papers.arxiv_2512_11910.glasserInterval`, `Papers.arxiv_2512_11910.strictMonoOn_glasserMap_interval` | Source: $a_k > 0$, distinct poles $b_1 < \dots < b_n$. Lean: `(n : ℕ) (a b : Fin n → ℝ)`, `glasserInterval n b j` for `j : Fin (n + 1)`. | $u(x) = x - \sum_{k=0}^{n-1} a_k / (x - b_k)$ is strictly increasing on each of the $n + 1$ open intervals separated by $b_0 < \dots < b_{n-1}$. | `Finset.univ`, `Set.Iio`, `Set.Ioo`, `Set.Ioi`, `Set.univ`. | Totalized division is evaluated only off the pole set (`notMem_range_of_mem_glasserInterval`); $n = 0$ yields `Set.univ`. | FAITHFUL |
| Eq. (4)–(5) (`EIMT.tex:44–47`) | `Papers.arxiv_2512_11910.glasserBranch`, `Papers.arxiv_2512_11910.hasDerivAt_glasserBranch`, `Papers.arxiv_2512_11910.integral_eq_sum_glasserInterval`, `Papers.arxiv_2512_11910.integral_pow_mul_comp_glasserMap_eq_sum`, `Papers.arxiv_2512_11910.integral_mul_comp_glasserMap_eq_sum`, `Papers.arxiv_2512_11910.eq5_and_eq7_printed_branch_count_counterexample` | Source: $a_k > 0$, $b_1 < \dots < b_n$, integrable integrand. Lean: `ha : ∀ k, 0 < a k`, `hb : StrictMono b`, `Integrable (fun x => g x * F (glasserMap n a b x))`. | $I_m = \sum_{j=0}^{n} \int_{I_j} x^m F(u(x))\,dx = \int_{\mathbb{R}} \sum_{j=0}^{n} x_j(u)^m x_j'(u) F(u)\,du$. | `glasserBranch`, `deriv`, `HasDerivAt`, `MeasureTheory.setIntegral`, `MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn`. | Repairs the printed summation upper limit $n \mapsto n + 1$ (`Fin (n + 1)`), with formal disproof in `eq5_and_eq7_printed_branch_count_counterexample` (see Formalization Notes). | REPAIRED (see Formalization Notes) |
| Eq. (6) (`EIMT.tex:50`) | `Papers.arxiv_2512_11910.glasserCharPoly`, `Papers.arxiv_2512_11910.glasserCharPoly_eval_eq`, `Papers.arxiv_2512_11910.glasserCharPoly_eq_prod_branches`, `Papers.arxiv_2512_11910.glasserCharPoly_eq_sum_esymm`, `Papers.arxiv_2512_11910.eq6_printed_sign_counterexample` | Source: $a_k > 0$, $b_1 < \dots < b_n$, $u \in \mathbb{R}$. Lean: `glasserCharPoly n a b u` on `Polynomial ℝ`, factored over `Fin (n + 1)` branches under `ha`, `hb`. | $(x - u)\prod_{k}(x - b_k) - \sum_{k} a_k \overline{\prod}_{l \ne k}(x - b_l) = \prod_{j=0}^{n}(x - x_j(u)) = x^{n+1} + \sum_{k=0}^{n} (-1)^{k+1} \sigma_{k+1} x^{n-k}$. | `Polynomial ℝ`, `Polynomial.X`, `Polynomial.C`, `glasserBranch`. | Repairs overall sign and alternating sign $(-1)^k \mapsto (-1)^{k+1}$ in Eq. (6), with formal disproof `eq6_printed_sign_counterexample` (see Formalization Notes). | REPAIRED (see Formalization Notes) |
| Eq. (7)–(8) (`EIMT.tex:52–57`) | `Papers.arxiv_2512_11910.glasserPowerSum`, `Papers.arxiv_2512_11910.glasserPowerSumPoly_eval`, `Papers.arxiv_2512_11910.glasserCharPoly_complex_powerSum_eval`, `Papers.arxiv_2512_11910.newton_powerSum_one_to_five`, `Papers.arxiv_2512_11910.eq8_and_eq9_printed_counterexamples` | Source: symmetric polynomials $\sigma_k$ and power sums $\tau_j = \sum_{k=0}^{n} x_k^j$. Lean: `(s : Multiset ℝ)` for Newton–Girard identities; arbitrary `a, b : Fin n → ℝ` for complex roots; `ha`, `hb` for real branch power sums. | Exact Newton–Girard recurrences for $\tau_1, \dots, \tau_5$ and polynomial evaluation $\tau_k(u) = T_k(u)$ over all $n + 1$ roots. | `Multiset.esymm`, `TauCeti` symmetric Newton identities, `glasserPowerSumPoly`. | Repairs branch upper limit $n \mapsto n + 1$ in Eq. (7) and coefficient/sign slips in $\tau_4, \tau_5$ in Eq. (8), with formal disproofs `eq5_and_eq7_printed_branch_count_counterexample` and `eq8_and_eq9_printed_counterexamples`. | REPAIRED (see Formalization Notes) |
| Eq. (9) (`EIMT.tex:59`) | `Papers.arxiv_2512_11910.glasserRootEsymmPoly_eval_of_two_le`, `Papers.arxiv_2512_11910.glasserRootEsymmPoly_one_eval`, `Papers.arxiv_2512_11910.glasserRootEsymmPoly_two_eval`, `Papers.arxiv_2512_11910.glasserRootEsymmPoly_three_eval`, `Papers.arxiv_2512_11910.glasserRootEsymmPoly_four_eval`, `Papers.arxiv_2512_11910.eq8_and_eq9_printed_counterexamples` | Source: $a_k, b_k \in \mathbb{R}$, $u \in \mathbb{R}$. Lean: `(n : ℕ) (a b : Fin n → ℝ) (u : ℝ)`. | $\sigma_1(u) = \beta_1 + u$, $\sigma_2(u) = \beta_2 + u\beta_1 - \alpha_1$, plus closed formulas for $\sigma_3(u)$, $\sigma_4(u)$, and general $\sigma_r(u)$ ($2 \le r \le n + 1$). | `glasserRootEsymmPoly`, `glasserCoeffAlpha`, `glasserCoeffBeta`. | Repairs sign of $\sigma_2(u)$ in Eq. (9) with formal disproof in `eq8_and_eq9_printed_counterexamples`. | REPAIRED (see Formalization Notes) |
| Eq. (10) (`EIMT.tex:63`) | `Papers.arxiv_2512_11910.sum_branch_pow_mul_deriv_eq_weightPoly`, `Papers.arxiv_2512_11910.glasser_monomial_reduction`, `Papers.arxiv_2512_11910.glasserWeightPoly_natDegree` | Source: $a_k \ge 0$, $b_k \in \mathbb{R}$, $m \in \mathbb{N}$, $x^m F(u(x))$ integrable. Lean: `ha : ∀ k, 0 ≤ a k`, `(m : ℕ)`, `(hF : Integrable (fun x => x ^ m * F (glasserMap n a b x)))`. | $\int_{\mathbb{R}} x^m F(u(x))\,dx = \int_{\mathbb{R}} q_m(u) F(u)\,du$ where $q_m(u) = \frac{1}{m+1}\frac{d}{du} T_{m+1}(u)$ is monic of degree $m$. | `glasserWeightPoly`, `Polynomial.derivative`, `glasserPowerSumPoly`. | Differentiates $\sum_{j=0}^{n} x_j(u)^{m+1} = T_{m+1}(u)$ via `HasDerivAt` and divides by $m + 1 > 0$. | FAITHFUL |
| Eq. (11)–(14) & $m = 4$ (`EIMT.tex:35, 67–70`) | `Papers.arxiv_2512_11910.glasser_integral_deg_zero`, `Papers.arxiv_2512_11910.glasser_integral_deg_one`, `Papers.arxiv_2512_11910.glasser_integral_deg_two`, `Papers.arxiv_2512_11910.glasser_integral_deg_three`, `Papers.arxiv_2512_11910.glasser_integral_deg_four` | Source: $a_k \ge 0$, $b_k \in \mathbb{R}$, $m \in \{0, 1, 2, 3, 4\}$, integrable integrand. Lean: `ha : ∀ k, 0 ≤ a k`, `hF`. | $q_0(x) = 1$, $q_1(x) = x$, $q_2(x) = x^2 + \alpha_1$, $q_3(x) = x^3 + 2\alpha_1 x + \sum_k a_k b_k$, $q_4(x) = x^4 + 3\alpha_1 x^2 + 2(\sum_k a_k b_k)x + (\alpha_1^2 + \sum_k a_k b_k^2)$. | `glasserWeightPoly_zero_eq` through `glasserWeightPoly_four_eq`. | Matches Equations (11)–(14) verbatim and supplies the $m = 4$ formula referenced on `EIMT.tex:35`. | FAITHFUL |
| Example 1, Eq. (15)–(18) (`EIMT.tex:78–86`) | `Papers.arxiv_2512_11910.example1_partial_fraction`, `Papers.arxiv_2512_11910.example1_integral_eq_reduced`, `Papers.arxiv_2512_11910.example1_integral_I1` | Source: $0 < b < a$. Lean: `{a b : ℝ} (hb : 0 < b) (hba : b < a)`. | $\int_0^\infty x^{-5/2}\exp\!\left[-\frac{1}{x}\left(\frac{1 - ax}{1 - bx}\right)^2\right]dx = \sqrt{\pi}(a - b + 1/2)$. | `Real.rpow`, `Real.exp`, `Real.sqrt`, `Set.Ioi`, `glasser_integral_deg_two`. | Follows the exact substitutions $x = v^2$, $v = 1/t$, reflection symmetry, and Eq. (13); non-vacuous e.g. at $b = 1, a = 2$. | FAITHFUL |
| Example 2, Eq. (19)–(20) (`EIMT.tex:89–94`) | `Papers.arxiv_2512_11910.example2_cotangent_series`, `Papers.arxiv_2512_11910.example2_truncated_map_eq`, `Papers.arxiv_2512_11910.example2_truncated_reduction`, `Papers.arxiv_2512_11910.example2_csch_integral_eq`, `Papers.arxiv_2512_11910.example2_not_integrableOn`, `Papers.arxiv_2512_11910.example2_period_existsUnique_zero`, `Papers.arxiv_2512_11910.example2_period_hasIntervalCauchyPV`, `Papers.arxiv_2512_11910.example2_period_intervalCauchyPV_eq`, `Papers.arxiv_2512_11910.example2_pv_hasSum`, `Papers.arxiv_2512_11910.example2_pv_tendsto_nat`, `Papers.arxiv_2512_11910.example2_truncated_pv_csch_eq`, `Papers.arxiv_2512_11910.example2_alpha_one_diverges`, `Papers.arxiv_2512_11910.example2_second_moment_not_integrableOn` | Source: Euler cotangent series for $x \notin \mathbb{Z}$, finite-pole truncation, Section 1 Cauchy PV integral $\int_0^\infty x \operatorname{csch}(x - \pi/\tan(\pi x))\,dx = \pi^2/4$, divergence of higher-moment extensions. Lean: unconditional for `example2_csch_integral_eq`, `example2_not_integrableOn`, `example2_period_hasIntervalCauchyPV`, `example2_pv_hasSum`, `example2_pv_tendsto_nat`, `example2_truncated_pv_csch_eq`; exact integrability/positivity hyps elsewhere. | Proves Euler's cotangent series, finite-pole reduction, $\int_0^\infty x \operatorname{csch}(x)\,dx = \pi^2/4$, Lebesgue non-integrability on $(0, \infty)$, periodwise `HasIntervalCauchyPV` on $(k, k + 1)$ summing (`HasSum` / `Tendsto`) to $\pi^2/4$, excised finite-truncation PV convergence to $\pi^2/4$ for all $N$, and divergence of $\alpha_1$ / higher moments. | `Real.csch`, `Real.tan`, `MeasureTheory.HasIntervalCauchyPV`, `MeasureTheory.intervalCauchyPV`, `example2InfMap`, `example2Branch`, `example2Zero`, `truncMap`, `truncBranch`, `HasSum`, `hasSum_zeta_two`, `glasser_integral_deg_one`. | `example2_not_integrableOn` proves Lebesgue non-integrability on $(0, \infty)$, and the PV theorems realize the Section 1 Cauchy principal value convention (`EIMT.tex:16, 33`) periodwise on $(k, k + 1)$ and on $(0, \infty)$ for every finite truncation $N$ (see Formalization Notes). | FAITHFUL |
| Example 3, Eq. (21)–(24) (`EIMT.tex:96–102`) | `Papers.arxiv_2512_11910.example3_rational_identity`, `Papers.arxiv_2512_11910.example3_rational_identity_of_sq`, `Papers.arxiv_2512_11910.example3_powerSum_and_weightPoly`, `Papers.arxiv_2512_11910.example3_integral_I3`, `Papers.arxiv_2512_11910.example3_integral_I3_of_sq`, `Papers.arxiv_2512_11910.example3_integral_I3_printed_counterexample`, `Papers.arxiv_2512_11910.nonvacuity_example3_param` | Source: $a \in \mathbb{R}$ with $a^2 = 2\pi + 9$. Lean: `{a : ℝ} (ha : a ^ 2 = 2 * Real.pi + 9)` plus concrete parameter witness `nonvacuity_example3_param`. | $\int_0^\infty (x^4 + 4x^2 + 1)\exp\!\left[-2x^2\left(\frac{x^2 - a^2}{x^2 - 9}\right)^2\right]dx = \sqrt{\frac{\pi}{8}}\left(\frac{35}{16} + 4\pi^2 + \frac{55\pi}{2}\right)$. | `example3A`, `example3B`, `glasserPowerSumPoly`, `glasserWeightPoly`, `glasser_polynomial_reduction`. | Notes the missing closing parenthesis `)` after $9$ in Eq. (22) ($\tau_5 = u(u^4 + 10\pi(u^2 + 9) + 20\pi^2)$) and repairs $11/4 \mapsto 55\pi/2$ in $I_3$ (Eq. (24)), with formal disproof `example3_integral_I3_printed_counterexample` (see Formalization Notes). | REPAIRED (see Formalization Notes) |
| Conclusion, Eq. (25) (`EIMT.tex:107–108`) | `Papers.arxiv_2512_11910.purePoleMap_strictAntiOn_interval`, `Papers.arxiv_2512_11910.purePole_polynomial_reduction`, `Papers.arxiv_2512_11910.purePole_monomial_reduction`, `Papers.arxiv_2512_11910.purePole_integral_deg_zero`, `Papers.arxiv_2512_11910.purePole_integral_deg_zero_eq_single_pole`, `Papers.arxiv_2512_11910.purePole_integral_deg_one`, `Papers.arxiv_2512_11910.nonvacuity_purePole_reduction_witness` | Source: $u_1(x) = \sum_{k=1}^n a_k / (x - b_k)$, $a_k \ge 0$, $b_k \in \mathbb{R}$, polynomial $p$, integrable integrand. Lean: `ha : ∀ k, 0 ≤ a k`, `(p : Polynomial ℝ)`, `Integrable (fun x => p.eval x * F (purePoleMap n a b x))`. | Full polynomial/monomial reduction $\int_{\mathbb{R}} p(x) F(u_1(x))\,dx = \int_{\mathbb{R}} u^{-2} q_{u_1}(u^{-1}) F(u)\,du$, Boole's identity $\int_{\mathbb{R}} F(u_1(x))\,dx = (\sum_k a_k)\int_{\mathbb{R}} F(u)/u^2\,du$, degree-1 reduction, and strict antitonicity on each branch interval. | `purePoleMap`, `purePoleBranch`, `purePoleCharPoly`, `purePoleWeightPoly`, `purePolePolyTransform`. | Coalesces repeated poles and drops zero residues; joint non-vacuity witness proved (`nonvacuity_purePole_reduction_witness`). | FAITHFUL |
| Conclusion, Ref. [5] Letac (1977) (`EIMT.tex:109`) | `Papers.arxiv_2512_11910.glasser_cauchy_branch_density_identity`, `Papers.arxiv_2512_11910.map_glasserMap_cauchyMeasure`, `Papers.arxiv_2512_11910.letac_normalized_cauchy_measurePreserving`, `Papers.arxiv_2512_11910.letac_cauchy_integral_invariance`, `Papers.arxiv_2512_11910.glasserMap_measurePreserving`, `Papers.arxiv_2512_11910.nonvacuity_letac_cauchy_witness` | Source: general $u(x) = x - \sum_k a_k/(x - b_k)$ ($a_k \ge 0$), Cauchy law with location $x_0$ and scale $\gamma > 0$, Lebesgue measure preservation. Lean: `ha : ∀ k, 0 ≤ a k`, `(x₀ : ℝ)`, `{γ : ℝ≥0} (hγ : γ ≠ 0)`. | Pushforward of `cauchyMeasure x₀ γ` under `glasserMap` is `cauchyMeasure (cauchyPushLoc ...) (cauchyPushScale ...)`; normalized `letacMap` is `MeasurePreserving` on `cauchyMeasure x₀ γ`; `glasserMap` is `MeasurePreserving` on Lebesgue `volume`. | `ProbabilityTheory.cauchyMeasure`, `ProbabilityTheory.cauchyPDFReal`, `MeasurePreserving`, `letacMap`. | Generalizes from $n = 1$ to arbitrary $n \in \mathbb{N}$, $a_k \ge 0$, $b_k \in \mathbb{R}$, $(x_0, \gamma)$; joint non-vacuity witness proved (`nonvacuity_letac_cauchy_witness`). | FAITHFUL |
| Conclusion, Eq. (26) (`EIMT.tex:110–111`) | `Papers.arxiv_2512_11910.cauchy_schlomilch_measurePreserving`, `Papers.arxiv_2512_11910.iterated_cauchy_schlomilch_gaussian`, `Papers.arxiv_2512_11910.cauchy_schlomilch_first_iterate_gaussian`, `Papers.arxiv_2512_11910.cauchy_schlomilch_second_iterate_gaussian`, `Papers.arxiv_2512_11910.eq26_printed_counterexample` | Source: iterates of $u_0(x) = x - 1/x$ applied to $e^{-x^2}$. Lean: unconditional for all `(k : ℕ)`. | $\int_{\mathbb{R}} \exp(-((u_0^{[k]})(x))^2)\,dx = \sqrt{\pi}$ for all $k \in \mathbb{N}$, including $k = 1$ (`(x^2 - 1)/x`) and repaired $k = 2$ (`(x^4 - 3 x^2 + 1)/(x (x^2 - 1))`). | `Function.iterate`, `MeasurePreserving`, `Real.exp`, `Real.sqrt`, `Real.pi`. | Repairs the printed numerator $1 - 2x \mapsto x^4 - 3x^2 + 1$ in the second iterate of $x - 1/x$, with formal disproof `eq26_printed_counterexample`. | REPAIRED (see Formalization Notes) |

## Formalization Notes

During formalization of `EIMT.tex` (`arXiv:2512.11910v1`), several
minor typographical slips in printed intermediate equations and concrete evaluations were identified,
disproved under standard Lean axioms, and repaired so that every downstream theorem holds verbatim:

1. **Branch summation upper limit in Equations (5) and (7) (`EIMT.tex:46, 52`, `arXiv:2512.11910v1`)**:
   As noted in `EIMT.tex:42` and Equation (4) (`EIMT.tex:44`), $n$ distinct real poles partition
   $\mathbb{R} \setminus \{b_1, \dots, b_n\}$ into $n + 1$ open monotonic intervals with $n + 1$
   inverse branches, whereas Equations (5) and (7) print $\sum_{k=1}^n$. The printed $n$-branch
   formula is formally disproved at $n = 1, a_1 = 1, b_1 = 0$ in
   `Papers.arxiv_2512_11910.eq5_and_eq7_printed_branch_count_counterexample`, and repaired to
   `Fin (n + 1)` throughout `BranchCalculus.lean`, `PolynomialIdentities.lean`, and
   `AlgebraicIdentities.lean`.

2. **Sign convention in Equation (6) (`EIMT.tex:50`, `arXiv:2512.11910v1`)**:
   The printed identity
   $(u - x)\prod_{k=1}^n (x - b_k) + \sum_{k=1}^n a_k \overline{\prod}_{l=1}^n (x - b_l) = x^{n+1} + \sum_{k=0}^n (-1)^k \sigma_{k+1} x^{n-k}$
   has leading coefficient $-1$ on the left-hand side and $+1$ on the right-hand side, and uses
   $(-1)^k$ in place of $(-1)^{k+1}$. This printed equality is disproved at
   $n = 1, a_1 = 1, b_1 = 0, u = 1, x = 2$ in
   `Papers.arxiv_2512_11910.eq6_printed_sign_counterexample`, and repaired to the monic
   characteristic polynomial
   $(x - u)\prod_{k=1}^n (x - b_k) - \sum_{k=1}^n a_k \overline{\prod}_{l \ne k} (x - b_l) = x^{n+1} + \sum_{k=0}^n (-1)^{k+1} \sigma_{k+1} x^{n-k}$
   in `Papers.arxiv_2512_11910.glasserCharPoly_eval_eq` and
   `Papers.arxiv_2512_11910.glasserCharPoly_eq_sum_esymm`.

3. **Coefficients and signs in Equations (8) and (9) (`EIMT.tex:56–57, 59`, `arXiv:2512.11910v1`)**:
   - In Equation (8), the printed $\tau_4$ has inverted signs on $2\sigma_2^2$ and $4\sigma_4$, and
     the printed $\tau_5$ has misprinted coefficients (listing $\sigma_1\sigma_4$ twice with $+1$).
     The exact Newton–Girard identities are
     $\tau_4 = \sigma_1^4 - 4\sigma_1^2\sigma_2 + 4\sigma_1\sigma_3 + 2\sigma_2^2 - 4\sigma_4$ and
     $\tau_5 = \sigma_1^5 - 5\sigma_1^3\sigma_2 + 5\sigma_1^2\sigma_3 + 5\sigma_1\sigma_2^2 - 5\sigma_1\sigma_4 - 5\sigma_2\sigma_3 + 5\sigma_5$
     (`Papers.arxiv_2512_11910.newton_powerSum_one_to_five`).
   - In Equation (9), the printed $\sigma_2 = \alpha_1 - \beta_2 - u\beta_1$ has the opposite sign;
     the exact identity is $\sigma_2 = \beta_2 + u\beta_1 - \alpha_1$
     (`Papers.arxiv_2512_11910.glasserRootEsymmPoly_two_eval`), which is also what Equation (13)
     requires for $q_2(u) = u^2 + \alpha_1$.
   - All three printed expressions are formally disproved on concrete witnesses in
     `Papers.arxiv_2512_11910.eq8_and_eq9_printed_counterexamples`.

4. **Lebesgue integrability and Cauchy principal value in Example 2 (`EIMT.tex:16, 33, 89–94`, `arXiv:2512.11910v1`)**:
   Because $x - \pi/\tan(\pi x)$ has a simple zero $r_k \in (k, k + 1)$ in every unit period
   (`Papers.arxiv_2512_11910.example2_period_existsUnique_zero`), the integrand
   $x \operatorname{csch}(x - \pi/\tan(\pi x))$ has non-integrable simple poles and fails to be
   Lebesgue-integrable on $(0, \infty)$
   (`Papers.arxiv_2512_11910.example2_not_integrableOn`). Consistent with the Cauchy
   principal value convention stated in Section 1 (`EIMT.tex:16, 33`), the formalization
   establishes the periodwise `MeasureTheory.HasIntervalCauchyPV` around each unique zero
   $r_k =$ `example2Zero k` $\in (k, k + 1)$
   (`Papers.arxiv_2512_11910.example2_period_hasIntervalCauchyPV` and
   `Papers.arxiv_2512_11910.example2_period_intervalCauchyPV_eq`), proves that summing the
   periodwise Cauchy principal values over $k \in \mathbb{N}$ converges (`HasSum` and partial-sum
   `Tendsto`) to $\pi^2 / 4$ (`Papers.arxiv_2512_11910.example2_pv_hasSum` and
   `Papers.arxiv_2512_11910.example2_pv_tendsto_nat`, matching the integer-cutoff
   principal-value interpretation), and proves that for every finite pole truncation level $N$,
   excising symmetric $\varepsilon$-balls around the $N + 1$ positive zeros of $u_N$ on
   $(0, \infty)$ yields an excised integral converging as $\varepsilon \to 0^+$ to $\pi^2 / 4$
   (`Papers.arxiv_2512_11910.example2_truncated_pv_csch_eq`). It also formalizes Euler's
   cotangent partial-fraction series (`example2_cotangent_series`), the finite-pole truncation
   reduction (`example2_truncated_reduction`), the target value
   $\int_0^\infty x \operatorname{csch}(x)\,dx = \pi^2/4$ (`example2_csch_integral_eq`), the
   divergence of $\alpha_1$ and $\sum_{k=1}^N k$ (`example2_alpha_one_diverges`), and the
   second-moment non-integrability (`example2_second_moment_not_integrableOn`). In addition,
   `CauchyPVReduction.lean` and `CauchyPVAnalytic.lean` formalize the general simple-pole Cauchy
   principal value branch-reduction framework (`glasser_pv_of_simplePole`,
   `cauchy_schlomilch_pv_of_simplePole`, `glasser_polynomial_reduction_pv_of_simplePole`,
   `glasser_polynomial_reduction_abs_pv_of_simplePole`, and
   `glasser_analytic_reduction_pv_of_simplePole` on open neighborhoods `U, V ⊆ ℂ` containing
   `ℝ`), accompanied by non-integrable simple-pole witnesses (`nonvacuity_cauchy_schlomilch_pv`
   and `nonvacuity_glasser_analytic_pv`) and the open-neighborhood Lebesgue analytic reduction
   `glasser_analytic_reduction_on` in `GeneralReduction.lean`.

5. **Final evaluation in Example 3 (Equation (24), `EIMT.tex:102`, `arXiv:2512.11910v1`)**:
   Integrating $(q_4(u) + 4 q_2(u) + 1)e^{-2u^2}$ on $(0, \infty)$ (where $\tau_5(u)$ in Equation
   (22) (`EIMT.tex:99`, with the missing closing parenthesis `)` restored after $9$) differentiates
   to $q_4(u)$ in Equation (23)) gives
   $\sqrt{\pi/8}\bigl(\frac{35}{16} + 4\pi^2 + \frac{55\pi}{2}\bigr)$ rather than
   $\sqrt{\pi/8}\bigl(\frac{35}{16} + 4\pi^2 + \frac{11}{4}\bigr)$ (the final term omits a factor
   of $10\pi$). The printed Equation (24) value is formally disproved in
   `Papers.arxiv_2512_11910.example3_integral_I3_printed_counterexample`, and the exact value
   is proved for arbitrary $a$ with $a^2 = 2\pi + 9$ in
   `Papers.arxiv_2512_11910.example3_integral_I3_of_sq`.

6. **Printed second iterate in Equation (26) (`EIMT.tex:110–111`, `arXiv:2512.11910v1`)**:
   Composing $u_0(x) = x - 1/x = (x^2 - 1)/x$ with itself gives
   $u_0(u_0(x)) = (x^4 - 3x^2 + 1)/(x(x^2 - 1))$ rather than the printed
   $(1 - 2x)/(x(x^2 - 1))$, for which $\exp(-((1 - 2x)/(x(x^2 - 1)))^2)$ approaches $1$ as
   $|x| \to \infty$, is not Lebesgue-integrable on $\mathbb{R}$, and has divergent Lebesgue integral
   $\int^- = \top$. Pointwise disagreement at $x = 2$, non-integrability, and $\int^- = \top$
   divergence are proved in `Papers.arxiv_2512_11910.eq26_printed_counterexample`, and the
   exact Gaussian identity is proved for every iterate $k \in \mathbb{N}$ in
   `Papers.arxiv_2512_11910.iterated_cauchy_schlomilch_gaussian` and
   `Papers.arxiv_2512_11910.cauchy_schlomilch_second_iterate_gaussian`.
