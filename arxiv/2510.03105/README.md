# Lower Bound for a Polynomial on a Product of Hyperellipsoids Using Geometric Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehdi Ghasemi and Murray Marshall, *"Lower Bound for a Polynomial on a
product of hyperellipsoids using geometric programming"* (`arXiv:2510.03105`, submitted
`2025-10-03`, updated `2025-10-06`; compiled against `new_short_version3.tex`, exact `vN`
revision not recorded in the local source metadata).

## Formalization Notes

All statements were checked against the compiled LaTeX source `new_short_version3.tex`
(`arXiv:2510.03105`, submitted `2025-10-03`, updated `2025-10-06`; exact `vN` revision not
recorded in the local source metadata).

### 1. Missing Nonzero-Coefficient Hypothesis $f_\alpha \neq 0$ in Lemma 4.2

- **Source location**: `new_short_version3.tex`, Section 4,
  Lemma 4.2, lines 465–477.
- **Note**:
  In Lemma 4.2, the authors assume $\alpha_i > 0$ for $i = 1,\dots,n$ and state:
  1. For $|\alpha| < d$, the minimum value of
     $$\sum_{i=1}^n z_i + (d - |\alpha|)\left[\left(\frac{f_\alpha}{d}\right)^d \prod_{i=1}^n \frac{\alpha_i^{\alpha_i}}{z_i^{\alpha_i}}\right]^{1/(d - |\alpha|)}$$
     on $(0,\infty)^n$ is $|f_\alpha|$, occurring at $z_i = \alpha_i \frac{|f_\alpha|}{d}$, $i = 1,\dots,n$.
  2. For $|\alpha| = d$, the minimum value of $\sum_{i=1}^n z_i$ subject to $z_i > 0$ and
     $\left(\frac{|f_\alpha|}{d}\right)^d \prod_{i=1}^n \frac{\alpha_i^{\alpha_i}}{z_i^{\alpha_i}} = 1$
     is $|f_\alpha|$, occurring at $z_i = \alpha_i \frac{|f_\alpha|}{d}$, $i = 1,\dots,n$.

  When $f_\alpha = 0$ (which is not excluded by the stated assumptions, even though Theorem 4.1(2)
  only invokes Lemma 4.2 for $\alpha \in \Delta(f) \subseteq \Omega(f)$ where $f_\alpha \neq 0$),
  both parts fail as stated:
  - In **part (1)**, the second term vanishes identically on $(0,\infty)^n$, so the objective
    equals $\sum_{i=1}^n z_i$. Its infimum over $(0,\infty)^n$ is $0 = |f_\alpha|$, but it is not
    attained at any point of $(0,\infty)^n$ (since $\sum_{i=1}^n z_i > 0$ for every
    $z \in (0,\infty)^n$), and the formula $z_i = \alpha_i \frac{|f_\alpha|}{d} = 0$ lies outside
    $(0,\infty)^n$.
  - In **part (2)**, the equality constraint evaluates to $0 = 1$, so the feasible subset of
    $(0,\infty)^n$ is empty (and $z_i = 0 \notin (0,\infty)^n$).
- **Lean counterexamples**:
  - [`counterexample_lemma42_part1`](Papers/arxiv_2510_03105/HypercubeLemma.lean): witnesses $n = 2$, even $d = 4$,
    $f = x_1^4 + x_2^4$ ($\deg f \le 4$), and $\alpha = (1,1)$ ($\alpha_i > 0$, $|\alpha| = 2 < 4$)
    for which no $z \in (0,\infty)^2$ attains the objective value $|f_\alpha| = 0$.
  - [`counterexample_lemma42_part2`](Papers/arxiv_2510_03105/HypercubeLemma.lean): witnesses $n = 2$, even $d = 2$,
    $f = x_1^2 + x_2^2$ ($\deg f \le 2$), and $\alpha = (1,1)$ ($\alpha_i > 0$, $|\alpha| = 2 = d$)
    for which the constraint set in $(0,\infty)^2$ is empty.
- **Amended Lean formalization**:
  - [`lemma42_part1`](Papers/arxiv_2510_03105/HypercubeLemma.lean) and [`lemma42_part2`](Papers/arxiv_2510_03105/HypercubeLemma.lean) add the
    explicit hypothesis `hfα : f.coeff α ≠ 0` (together with `hd_even : Even d` in part (1) from the
    standing section assumption, so that $(f_\alpha / d)^d = (|f_\alpha| / d)^d$), under which the
    minimum is attained in $(0,\infty)^n$ at $z_i = \alpha_i |f_\alpha| / d$ with value $|f_\alpha|$.
    Theorem 4.1(2) ([`hypercube_case_part2`](Papers/arxiv_2510_03105/HypercubeBound.lean)) holds without modification
    because every $\alpha \in \Delta(f)$ satisfies $f_\alpha \neq 0$.

## Source & Attribution

- **Title**: *Lower Bound for a Polynomial on a product of hyperellipsoids using geometric programming*
- **Author(s)**: Mehdi Ghasemi, Murray Marshall
- **Copyright**: Copyright © 2025 Mehdi Ghasemi, Murray Marshall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03105 (`arXiv:2510.03105v1`, submitted `2025-10-03`, updated `2025-10-06`; source TeX `new_short_version3.tex`, exact `vN` revision not recorded in local metadata); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical results in Sections 1–4 of `arXiv:2510.03105` (Theorems 2.1, 3.1, and 4.1,
Footnote 2, Lemma 4.2, Remark 4.3, and the accompanying examples and feasibility criteria) are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`
placeholders. Numerical benchmark tables (Tables 1–3) report empirical SAGE/SDP runtimes and
relative errors on random instances and are not formalized. In Lemma 4.2, the implicit assumption
$f_\alpha \neq 0$ required for positivity of the objective minimum / constraint set is made
explicit, with compiling counterexamples when $f_\alpha = 0$ documented in
`## Formalization Notes`.

## Main Results

- **Unconstrained GP Lower Bound (Section 2, Theorem 2.1)**: For an even integer $d \ge 2$ and
  $f \in \mathbb{R}[x_1,\dots,x_n]$ with $\deg(f) \le d$, `gpLowerBound d f` is defined as
  $f(0) - \rho(f)$ in `EReal`, where $\rho(f)$ minimizes the geometric program
  `gpObjective d f z` over `GPFeasible d f z`. Whenever feasible, the infimum is attained
  (`exists_isMinOn_gpFeasible`), $f - f_{\mathrm{gp}}$ is a sum of binomial squares
  (`exists_gpLowerBound_eq_coe_of_nonempty`), and `gpLowerBound_le_eval` holds everywhere on
  $\mathbb{R}^n$.
- **Lasserre Hierarchy & Product of Hyperellipsoids (Section 3, Footnote 2 & Theorem 3.1)**:
  For constraints $g_j(x) = 1 - \sum_{i \in I_j} (x_i / N_i)^d$ ($j = 1,\dots,m$) defined over a
  partition $I_1,\dots,I_m$ of $\{1,\dots,n\}$ with $N_i > 0$, the Lagrangian geometric-programming
  bound `sBound d f g` satisfies $s(f,\mathbf{g}) \le f_{\mathrm{sos},\mathbf{g}}^{(d)} \le
  f_{*,\mathbf{g}}$ (`sBound_le_lasserreSosBound`, `lasserreSosBound_le_polyInf`) and equals
  $f(0) + \sum_{j=1}^m c_j - \rho$ (`the_algorithm`), where
  $c_j = \max\{f_{d,i} N_i^d, 0 : i \in I_j\}$ and $\rho = \mathrm{ellipsoidGpRho}\;d\;f\;N\;I$.
- **Hypercube Comparison & Partition Monotonicity (Section 4, Theorem 4.1, Lemma 4.2, Remark 4.3)**:
  When $m = n$ and $I_j = \{j\}$, `sBound d f (hypercubeG d N)` is bounded below by the trivial
  hypercube bound `trivialBound f N` (`hypercube_case_part1`), with equality whenever $f_{d,i} \le 0$
  for all $i$ (`hypercube_case_part2`) or $\deg(f) < d$
  (`hypercube_case_part2_of_totalDegree_lt`), and strict inequality for $f = x_1^2 - x_1$
  (`example_hypercube_strict_gt`). Partition refinement and single-ellipsoid scaling inequalities
  are proved in `remark43_part1`, `remark43_part2`, and `remark43_part3`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 ($\Omega$, $\Delta$, binomial squares) | Index sets, binomials, sums of binomial squares, decompositions | [`Defs.lean`](Papers/arxiv_2510_03105/Defs.lean) |
| Section 2 (Hurwitz–Reznick agiform step) | Binomial-square agiform inequality and GP summand certificates | [`HurwitzAgiform.lean`](Papers/arxiv_2510_03105/HurwitzAgiform.lean) |
| Section 2 (Theorem 2.1, Program (1)) | Unconstrained GP lower bound, attainment, and feasibility criteria | [`UnconstrainedGP.lean`](Papers/arxiv_2510_03105/UnconstrainedGP.lean) |
| Sections 1 & 3 (Footnote 2, Theorem 3.1, Program (3)) | Lagrangian bound `sBound`, Lasserre SOS comparison, hyperellipsoid GP | [`HyperellipsoidGP.lean`](Papers/arxiv_2510_03105/HyperellipsoidGP.lean) |
| Section 4 (Trivial bound, Lemma 4.2) | Trivial hypercube bound, weighted AM–GM lemma, and counterexamples | [`HypercubeLemma.lean`](Papers/arxiv_2510_03105/HypercubeLemma.lean) |
| Section 4 (Theorem 4.1, Remark 4.3) | Hypercube comparison theorem, strict-gap example, and monotonicity | [`HypercubeBound.lean`](Papers/arxiv_2510_03105/HypercubeBound.lean) |
| Umbrella export | Public re-export of all paper modules | [`../arxiv-2510.03105.lean`](Papers/arxiv_2510_03105/) |
