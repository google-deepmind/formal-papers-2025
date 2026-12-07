# Local Shearer Bound (`arXiv:2501.00567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anders Martinsson and Raphael Steiner, *Local Shearer bound*
(`arXiv:2501.00567v1`, submitted 2024-12-31), constructed unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalizable theorem statements in `main.tex` (`arXiv:2501.00567v1`)
hold as stated and are proved unconditionally in Lean 4 under standard Lean axioms. The note
below records a local inequality adjustment made while formalizing the proof of Theorem 2.1.

### 1. Sign of the cross-term in the Section 2 perturbation step

- **Source location**: `main.tex`, Section 2 (proof of Theorem 2.1, lines 286–287).
- **Statement discrepancy in proof step**:
  In lines 286–287, with $x = \frac{w(N_G(v))}{w(v)}$ and $z = \varepsilon(w(v) - w(N_G(v)))$, the
  manuscript drops the cross-term $-\varepsilon(w(v) + w(N_G(v)))(xz f'(x) - 2\varepsilon^2)$ by
  annotating:
  $$xz f'(x) - 2\varepsilon^2 < 0.$$
  When $w(N_G(v)) > w(v)$, one has $x > 1$ and $z = \varepsilon(w(v) - w(N_G(v))) < 0$, while
  $f'(x) < 0$ on $(0, \infty)$; consequently $xz f'(x) > 0$. For sufficiently small
  $\varepsilon > 0$, this makes $xz f'(x) - 2\varepsilon^2 > 0$, reversing the strict inequality
  between lines 286 and 287.
- **Formal witness**:
  `Papers.arxiv_2501_00567.pathGraph_three_proof_step_discrepancy` (in
  `Papers/arxiv_2501_00567/WeightedShearer.lean`) verifies this on the triangle-free three-vertex
  path `pathGraph 3` with normalized positive vertex weights $w \equiv 1 / 3$ and
  $\varepsilon = 1 / 100 \in (0, 1)$ at the degree-$2$ middle vertex $1 : \mathrm{Fin}\;3$, where
  $x = 2$, $z = -1 / 300$, $0 < xz f'(x) - 2\varepsilon^2$, and
  $$(1 - \varepsilon(w(1) + w(N_G(1))))(f(x) + xz f'(x) - 2\varepsilon^2)
    < f(x) + xz f'(x) - 2\varepsilon^2 - \varepsilon(w(1) + w(N_G(1))) f(x).$$
- **Proof adjustment**:
  Using $|xf'(x)| < 1$ and $|z| \le \varepsilon$, the additional term satisfies
  $-\varepsilon(w(v) + w(N_G(v)))(xz f'(x)) \ge -\varepsilon^2$, while
  $2\varepsilon(w(v) + w(N_G(v)))\varepsilon^2 \ge 0$. Absorbing $-\varepsilon^2$ into
  $-3\varepsilon^2$ in `Papers.arxiv_2501_00567.shearerFunc_step_lower_bound` (and choosing
  $\varepsilon = \delta_0 / 6$ and $\delta = \delta_0 - \delta_0^2 / 12$ in the contradiction
  step of `exists_indepProb_ge_shearerFunc_weighted`) yields the unmodified statement of
  Theorem 2.1 unconditionally.

## Source & Attribution

- **Title**: *Local Shearer bound*
- **Author(s)**: Anders Martinsson, Raphael Steiner
- **Copyright**: Copyright © 2024 Anders Martinsson, Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00567 (`arXiv:2501.00567`, version `v1`, 2024-12-31); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, analytic estimates, auxiliary reductions, and main theorems in
`main.tex` are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or `sorry`s:

- **Section 2 (Weighted Local Shearer Bound, Theorem 2.1)**: defines Shearer's function
  $f(x)$ via continuous extension of $((1 - x) + x \ln x)/(x - 1)^2$, verifies its integral
  representation, strict monotonicity, convexity, ODE $x(x-1)f'(x) + (x+1)f(x) = 1$, and
  asymptotic $f(x) \sim (\ln x)/x$, and proves the vertex-weighted bound
  $\mathbb{P}_{I \sim p}[v \in I] \ge f(w(N_G(v))/w(v))$ by induction on $|V(G)|$ and compactness.
- **Section 1 & Section 3 Main Theorems**:
  - **Local Shearer bound (Theorem 1.2, resolving Conjecture 1.1)**:
    specializes Theorem 2.1 to unit vertex weights, yielding both independent-set probability
    distribution bounds and measurable local-demand $h$-colorings (`SimpleGraph.HasDemandColoring`).
  - **Vertex-count bound (Theorem 1.4, resolving Conjecture 1.3)**:
    proves the Kelly–Postle Proposition 5.2 reduction (Proposition 3.1) and iterated $D$-core
    peeling to establish $\chi_f(G) \le (\sqrt{2} + o(1))\sqrt{n / \ln n}$.
  - **Edge-count bound (Theorem 1.5)**: isolates positive-degree vertices and combines
    unit-weighted, degree-weighted, and degree-proportional neighborhood distributions with the
    three-term AM–GM inequality to prove $\chi_f(G) \le (18^{1/3} + o(1)) m^{1/3} / (\ln m)^{2/3}$.
  - **Spectral bound (Theorem 1.6)**: decomposes into connected components, applies the
    nonnegative Perron–Frobenius eigenvector theorem (Theorem 3.2), and proves
    $\chi_f(G) \le 1 / f(\rho(G)) = (1 + o(1)) \rho(G) / \ln \rho(G)$.
- **Open Integral Spectral Conjecture (Conjecture 1.7)**: the paper's integral-chromatic
  strengthening $\chi(G) \le (1 + o(1)) \rho(G) / \ln \rho(G)$ is formulated canonically as
  `SimpleGraph.MartinssonSteinerSpectralChromaticConjecture` (in
  `PaperLib.Combinatorics.SpectralGraph.SpectralColoring`), together with its conditional
  fractional consequence `martinssonSteinerSpectralChromaticConjecture_implies_fractional`.

## Modules

- [`Papers.arxiv_2501_00567.ShearerFunction`](Papers/arxiv_2501_00567/ShearerFunction.lean): Shearer's function
  `shearerFunc`, integral representation, $C^1$ regularity, ODE, derivative estimates, asymptotics,
  and perturbation lower bounds.
- [`Papers.arxiv_2501_00567.WeightedShearer`](Papers/arxiv_2501_00567/WeightedShearer.lean): neighborhood ratio bound
  under exponential tilting, vertex-weighted local Shearer theorem
  `exists_indepProb_ge_shearerFunc_weighted`, measurable $h$-coloring and independence-number
  corollaries, and the `pathGraph 3` proof-step witness.
- [`Papers.arxiv_2501_00567.Reductions`](Papers/arxiv_2501_00567/Reductions.lean): neighborhood independent-set
  distributions, Kelly–Postle reduction `eventually_fractionalChromaticNumber_le_of_hasDemandColoring`,
  and Perron–Frobenius eigenvectors `exists_nonneg_eigenvector_realSpectralRadius`.
- [`Papers.arxiv_2501_00567.MainTheorems`](Papers/arxiv_2501_00567/MainTheorems.lean): Theorems 1.2, 1.4, 1.5, and 1.6,
  vertex-count and edge-count extrema, and Conjecture 1.7 bridge.

## Proof-Step Notes

An intermediate inequality in Section 2 (`main.tex` lines 286–287) drops a cross-term that can
have the opposite sign when $w(N_G(v)) > w(v)$; see `## Formalization Notes` for the exact
formalization note and Lean witness.
