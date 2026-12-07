# Total Positivity and Dependence of Order Statistics (`arXiv:2501.08939`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Enrique de Amo, José Juan Quesada-Molina,
and Manuel Úbeda-Flores, *Total positivity and dependence of order statistics* (`arXiv:2501.08939`
(`v1`), *AIMS Mathematics*, vol. 8, no. 12 (2023), 30717–30730,
[`doi:10.3934/math.20231570`](https://doi.org/10.3934/math.20231570)).

## Formalization Notes

The notes below record mathematical statement discrepancies and hypothesis clarifications
identified while formalizing Enrique de Amo, José Juan Quesada-Molina, and Manuel Úbeda-Flores,
*Total positivity and dependence of order statistics* (`arXiv:2501.08939` (`v1`), *AIMS
Mathematics*, vol. 8, no. 12 (2023), 30717–30730, `doi:10.3934/math.20231570`,
`Total_positivity.tex`), together with the amended statements and compiling Lean 4 counterexamples
on genuine carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean).

### 1. Theorem 3 (label `pro:charac`, `Total_positivity.tex:147–171`): Positivity or Product-Support Condition Needed for $\mathrm{MTPP}_2(\alpha) \implies \mathrm{MTP}_2(\alpha)$

- **Compiled statement**: Theorem 3 (`Total_positivity.tex:147–148`) states unconditionally that a
  $d$-dimensional random vector $\mathbf{X}$ is $\mathrm{MTP}_2(\alpha)$ if, and only if, it is
  $\mathrm{MTPP}_2(\alpha)$.
- **Note**: While $\mathrm{MTP}_2(\alpha) \implies \mathrm{MTPP}_2(\alpha)$ holds
  unconditionally, the converse $\mathrm{MTPP}_2(\alpha) \implies \mathrm{MTP}_2(\alpha)$ fails
  in dimension $d \ge 3$ when the joint density $f$ is allowed to vanish (even for continuous,
  compactly supported probability densities). In the telescoping product at
  `Total_positivity.tex:167–169`, canceling intermediate factors $h(\alpha \mathbf{z}^{i+1,j})$
  and $h(\alpha \mathbf{z}^{i,j+1})$ requires those values to be strictly positive. This is the
  classical support-connectedness condition of Karlin and Rinott (1980, Proposition 2.2 /
  Theorem 2.1); in particular, the equivalence holds whenever $f$ is strictly positive everywhere
  or, more generally, whenever its positivity set $\{z \mid 0 < f(z)\}$ is a Cartesian product
  $\prod_{i=0}^{d-1} S_i$.
- **Counterexample**:
  `Papers.arxiv_2501_08939.exists_isMTPP2Dir_and_not_isMTP2Dir` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) constructs a nonnegative, continuous,
  compactly supported probability density $f : \mathbb{R}^3 \to \mathbb{R}$ ($\int f = 1$) that is
  $\mathrm{MTPP}_2(\mathbf{1})$ yet fails $\mathrm{MTP}_2(\mathbf{1})$ (positive on four
  axis-parallel pairs around the origin whose pairwise coordinate intervals do not overlap on two
  coordinates simultaneously, while vanishing at the componentwise infimum and supremum).
- **Formalization**:
  - Unconditional forward direction:
    `Papers.arxiv_2501_08939.isMTP2Dir_implies_isMTPP2Dir`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).
  - Equivalence under strict positivity ($f(x) > 0$ for all $x \in \mathbb{R}^d$):
    `Papers.arxiv_2501_08939.isMTP2Dir_iff_isMTPP2Dir_of_pos`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).
  - Equivalence under Cartesian-product positivity set ($\{z \mid 0 < f(z)\} = \prod_i S_i$):
    `Papers.arxiv_2501_08939.isMTP2Dir_iff_isMTPP2Dir_of_prodSupport`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).

### 2. Proposition 4 (label `pro:charden`, `Total_positivity.tex:175–187`): Positivity or Product-Support Condition Needed for the Cut-Inequality Converse

- **Compiled statement**: Proposition 4 (`Total_positivity.tex:175–180`) states unconditionally
  that a $d$-dimensional random vector $\mathbf{X}$ with joint density $h$ is
  $\mathrm{MTP}_2(\alpha)$ if, and only if,
  $h(\alpha \mathbf{x}) h(\alpha \mathbf{x}') \ge h(\alpha \mathbf{x}'^j) h(\alpha \mathbf{x}^j)$
  for all $\mathbf{x} \le \mathbf{x}'$ and $1 \le j \le d - 1$.
- **Note**: The cut inequality for all $\mathbf{x} \le \mathbf{x}'$ and
  $1 \le j \le d - 1$ implies $\mathrm{MTPP}_2(\alpha)$ unconditionally, and therefore implies
  $\mathrm{MTP}_2(\alpha)$ when $h > 0$ (or when $\{z \mid 0 < h(z)\} = \prod_i S_i$). Without
  such a support condition, however, a probability density can satisfy every cut inequality while
  failing $\mathrm{MTP}_2(\mathbf{1})$.
- **Counterexamples**:
  - Point-support nonnegative function: `Papers.arxiv_2501_08939.exists_cut_ineq_and_not_isMTP2Dir`
    in [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) exhibits
    $h = \mathbf{1}_{\{(1, 0, 1, 0),\, (0, 1, 0, 1)\}} : \mathbb{R}^4 \to \mathbb{R}$: for every
    $\mathbf{x} \le \mathbf{x}'$ and every $j \in \{1, 2, 3\}$, the split vectors
    $\mathbf{x}'^j$ and $\mathbf{x}^j$ cannot simultaneously lie in $\{(1, 0, 1, 0), (0, 1, 0, 1)\}$
    unless $\mathbf{x} = \mathbf{x}'$, so the right-hand side of Eq. (3.2) is at most the left-hand
    side, yet $h(1, 0, 1, 0)\, h(0, 1, 0, 1) = 1 > 0 = h(1, 1, 1, 1)\, h(0, 0, 0, 0)$.
  - Genuine probability density ($\int h = 1$, $h \ge 0$ piecewise constant on $\mathbb{R}^4$):
    `Papers.arxiv_2501_08939.exists_probDensity_cut_ineq_and_not_isMTP2Dir`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean)).
- **Formalization**:
  - Unconditional forward direction:
    `Papers.arxiv_2501_08939.isMTP2Dir_implies_cut_ineq`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).
  - Unconditional reduction from the cut inequality to $\mathrm{MTPP}_2(\alpha)$:
    `Papers.arxiv_2501_08939.cut_ineq_implies_isMTPP2Dir`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).
  - Full equivalence under strict positivity ($h(x) > 0$ for all $x \in \mathbb{R}^d$) and under
    Cartesian-product positivity set:
    `Papers.arxiv_2501_08939.isMTP2Dir_iff_cut_ineq_of_pos`,
    `Papers.arxiv_2501_08939.isMTP2Dir_iff_cut_ineq_of_prodSupport`
    ([`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean)).

### 3. Proposition 5 (`Total_positivity.tex:192–219`): Equivalence Requires $\mathrm{MTP}_2(\alpha)$ or Positivity / Product Support

- **Compiled statement**: Proposition 5 (`Total_positivity.tex:192–193`) states that a
  $d$-dimensional random vector $\mathbf{X}$ is $\mathrm{MTPP}_2(\alpha)$ if, and only if, the
  joint survival function $\overline{H}$ of $\alpha \mathbf{X}$ is $\mathrm{MTPP}_2(\mathbf{1})$.
- **Note**: Both directions fail without strengthening $\mathrm{MTPP}_2(\alpha)$ to
  $\mathrm{MTP}_2(\alpha)$ or imposing strict positivity / product support.
  - *Forward direction*: When $d \ge 3$ and $f$ is allowed to vanish, $\mathrm{MTPP}_2(\alpha)$ does
    not imply $\mathrm{MTP}_2(\alpha)$ (Theorem 3), and integrating $f$ over orthants does not
    preserve $\mathrm{MTPP}_2(\mathbf{1})$ without $\mathrm{MTP}_2(\alpha)$ or strict positivity /
    product support.
  - *Converse direction*: Even in dimension $d = 2$ with $\alpha = \mathbf{1}$, nonnegativity of
    the double integral of $g(\mathbf{y}) g(\mathbf{y}') - g(\mathbf{y}'^j) g(\mathbf{y}^j)$ over
    boxes (`Total_positivity.tex:214–218`) does not force the integrand to be pointwise nonnegative
    (right corner set increasingness RCSI is strictly weaker than positive likelihood ratio
    dependence PLRD).
- **Counterexamples**:
  - *Forward failure under $\mathrm{MTPP}_2(\mathbf{1})$ alone*:
    `Papers.arxiv_2501_08939.exists_isMTPP2Dir_and_not_isMTPP2Dir_dirJointSurvival` in
    [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) constructs the
    two-box probability density $f = \frac{1}{2}\mathbf{1}_{(0,1]\times(1,2]\times(0,1]} +
    \frac{1}{2}\mathbf{1}_{(1,2]\times(0,1]\times(1,2]}$ on $\mathbb{R}^3$: every 2D slice fixing
    one coordinate intersects at most one box and is separable, so $f$ is
    $\mathrm{MTPP}_2(\mathbf{1})$, yet $\overline{H}(1, 0, 0)\,\overline{H}(0, 1, 0) =
    \frac{1}{4} > 0 = \overline{H}(0, 0, 0)\,\overline{H}(1, 1, 0)$.
  - *Converse failure*:
    `Papers.arxiv_2501_08939.exists_dirJointSurvival_isMTPP2_and_not_isMTPP2Dir` in
    [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) constructs a
    piecewise-constant probability density $f : \mathbb{R}^2 \to \mathbb{R}$ on $(0, 3]^2$ with
    cell weights $\frac{1}{18}\begin{pmatrix} 3 & 1 & 2 \\ 1 & 2 & 1 \\ 2 & 1 & 5 \end{pmatrix}$:
    its upper-orthant joint survival function $\overline{H}$ is $\mathrm{TP}_2$
    ($\mathrm{MTPP}_2(\mathbf{1})$), whereas $f$ fails $\mathrm{TP}_2$ on $\{0.5, 1.5\} \times
    \{1.5, 2.5\}$ since $f(0.5, 1.5)\, f(1.5, 2.5) = \frac{1}{18^2} < \frac{4}{18^2} =
    f(1.5, 1.5)\, f(0.5, 2.5)$.
- **Formalization**:
  - Forward implication from $\mathrm{MTP}_2(\alpha)$:
    `Papers.arxiv_2501_08939.isMTP2Dir_implies_dirJointSurvival_isMTPP2One`
    ([`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean)).
  - Forward implications from strictly positive or product-supported $\mathrm{MTPP}_2(\alpha)$:
    `Papers.arxiv_2501_08939.isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos`,
    `Papers.arxiv_2501_08939.isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_prodSupport`
    ([`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean)).

### 4. Proposition 6 (`Total_positivity.tex:223–261`): Marginalization Requires $\mathrm{MTP}_2(\alpha)$ or Positivity / Product Support

- **Compiled statement**: Proposition 6 (`Total_positivity.tex:223–224`) states that if
  $\mathbf{X} = (X_1, \dots, X_d)$ is $\mathrm{MTPP}_2(\alpha)$, then any subvector
  $(X_{i_1}, \dots, X_{i_k})$ is $\mathrm{MTPP}_2(\alpha^*)$, where
  $\alpha^* = (\alpha_{i_1}, \dots, \alpha_{i_k})$.
- **Note**: When the joint density $f$ is allowed to vanish, $\mathrm{MTPP}_2(\alpha)$ alone does
  not imply $\mathrm{MTP}_2(\alpha)$ in dimension $d \ge 3$ (Theorem 3), and the marginalization
  proof (`Total_positivity.tex:246–259`) divides by density values
  $g(x_j', x_i', x_k, x^{(j,i,k)})$, $g(x_j, x_i', x_k, x^{(j,i,k)})$, and
  $g(x_j, x_i, x_k, x^{(j,i,k)})$. Under $\mathrm{MTP}_2(\alpha)$ (or $\mathrm{MTPP}_2(\alpha)$
  together with strict positivity or Cartesian-product support), marginalization holds via the
  Ahlswede–Daykin inequality. Without those hypotheses, marginalizing an
  $\mathrm{MTPP}_2(\mathbf{1})$ probability density fails even for $d = 3$.
- **Counterexample**:
  `Papers.arxiv_2501_08939.exists_isMTPP2Dir_and_not_isMTPP2Dir_marginalDrop` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) shows that
  integrating out the third coordinate of the same $\mathrm{MTPP}_2(\mathbf{1})$ probability
  density $f = \frac{1}{2}\mathbf{1}_{(0,1]\times(1,2]\times(0,1]} +
  \frac{1}{2}\mathbf{1}_{(1,2]\times(0,1]\times(1,2]}$ produces the 2D marginal
  $\frac{1}{2}\mathbf{1}_{(0,1]\times(1,2]} + \frac{1}{2}\mathbf{1}_{(1,2]\times(0,1]}$, which
  fails $\mathrm{MTPP}_2(\mathbf{1})$ on $\{0.5, 1.5\}^2$ ($\frac{1}{4} > 0$).
- **Formalization**:
  - Under `IsMTP2Dir α f`: `Papers.arxiv_2501_08939.isMTP2Dir_marginalDrop` and
    `Papers.arxiv_2501_08939.isMTP2Dir_marginalSubvec`
    ([`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean)).
  - Under `IsMTPP2Dir α f` with strict positivity or product support:
    `Papers.arxiv_2501_08939.isMTPP2Dir_marginalDrop_of_pos`,
    `Papers.arxiv_2501_08939.isMTPP2Dir_marginalSubvec_of_pos`,
    `Papers.arxiv_2501_08939.isMTPP2Dir_marginalDrop_of_prodSupport`, and
    `Papers.arxiv_2501_08939.isMTPP2Dir_marginalSubvec_of_prodSupport`
    ([`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean)).

### 5. Proposition 12 (`Total_positivity.tex:386–401`): Distinct Indices $i \ne j$ and Lebesgue Density

- **Compiled statement**: Proposition 12 (`Total_positivity.tex:386–388`) states
  $\mathrm{PLRD}(X_{(i)}, X_{(j)})$ for every $(i, j)$ with $1 \le i, j \le d$, and Section 4
  leaves the Lebesgue density assumption on the parent distribution implicit in the theorem
  statement after introducing $f$ and $F$ at `Total_positivity.tex:335`.
- **Note**: The proof immediately assumes without loss of generality $i < j$ and uses the
  bivariate joint Lebesgue density $h_{i,j}$ from Eq. (4.1). When $i = j$, $(X_{(i)}, X_{(i)})$ is
  supported on the Lebesgue-null diagonal $\{u = v\}$ and never admits a two-dimensional Lebesgue
  density.
- **Counterexample**:
  `Papers.arxiv_2501_08939.not_isPLRD_self` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) proves
  $\neg\,\mathrm{PLRD}(Y, Y)$ for every random variable $Y$ on any probability space.
- **Formalization**:
  - `Papers.arxiv_2501_08939.orderStat_isPLRD`
    ([`OrderStatPLRDAndCIS.lean`](Papers/arxiv_2501_08939/OrderStatPLRDAndCIS.lean)) adds the explicit hypotheses
    `i ≠ j` and a Lebesgue density `f` of `μ`.

### 6. Propositions 11, 13, and 14 (`Total_positivity.tex:354–384, 403–439`): Lower-Bounded Support for DFR and Explicit Density

- **Standing density assumption (`Total_positivity.tex:335`)**: Section 4 introduces the i.i.d.
  sample $X_1, \dots, X_d$ with density function $f$ and distribution function $F$, and uses
  Eqs. (4.1)–(4.2) throughout Propositions 11–14. The Lean theorems pass `hfm : Measurable f`,
  `hf_nn : ∀ t, 0 ≤ f t`, and `hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)`
  explicitly (and deduce `NullSingletonClass μ` automatically from `hμ`).
- **Impossibility of global DFR on all of $\mathbb{R}$ and arbitrary lower support bound $[a, \infty)$**:
  The decreasing failure rate class `ProbabilityTheory.IsDFR` (`PaperLib.Statistics.Survival.MonotoneHazard`)
  follows standard reliability theory by requiring $\overline{F}(s + \delta)\overline{F}(t) \le
  \overline{F}(t + \delta)\overline{F}(s)$ on $[0, \infty)$ ($0 \le s \le t$, $\delta \ge 0$). In
  fact, no real measure (and in particular no probability measure) on $\mathbb{R}$ can satisfy
  either the cross-multiplied DFR inequality or the quotient monotonicity of $\overline{F}(x + y) /
  \overline{F}(x)$ for all $x \in \mathbb{R}$, as proved in
  `Papers.arxiv_2501_08939.not_global_dfr` and `Papers.arxiv_2501_08939.not_global_dfr_div`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean)).
  Accordingly, Propositions 11 and 14 are formalized both in standard nonnegative-lifetime form
  with `h0 : μ (Set.Iio 0) = 0` (`orderStatDiff_isPosRegressionDep_of_isDFR`,
  `orderStatSpacing_isCondIncInSeq_of_isDFR`) and for an arbitrary lower support bound $a \in \mathbb{R}$
  with `ha : μ (Set.Iio a) = 0` and DFR residual-survival monotonicity on $[a, \infty)$
  (`orderStatDiff_isPosRegressionDep_of_isDFR_on_Ici`,
  `orderStatSpacing_isCondIncInSeq_of_isDFR_on_Ici` in
  [`OrderStatSpacingsDependence.lean`](Papers/arxiv_2501_08939/OrderStatSpacingsDependence.lean)).

### 7. Proposition 9 (`Total_positivity.tex:290–296`): Monotone Coordinate Transformations and Pushforward Jacobians

- **Compiled statement & proof**: Proposition 9 (`Total_positivity.tex:290–296`) states that
  coordinatewise non-decreasing transformations $f_1, \dots, f_d$ preserve
  $\mathrm{MTPP}_2(\alpha)$, with proof at `Total_positivity.tex:293–295` writing $g(x) =
  f(\alpha_1 f_1^{-1}(\alpha_1 x_1), \dots, \alpha_d f_d^{-1}(\alpha_d x_d))$.
- **Counterexample & clarifications**:
  - In general, non-injective non-decreasing maps $f_i$ can create point masses so that the
    pushforward random vector need not have a Lebesgue density
    (`Papers.arxiv_2501_08939.exists_monotone_pushforward_no_density` in
    [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean)).
  - For strictly increasing differentiable coordinate maps, the pushforward Lebesgue density
    carries the nonnegative separable Jacobian factor $\prod_{i=0}^{d-1} (\varphi_i^{-1})'(y_i)$
    (restricted to $\prod_i \mathrm{range}(\varphi_i)$ when non-surjective), omitted in
    `Total_positivity.tex:294`. Because a nonnegative separable factor cancels on both sides of the
    $\mathrm{TP}_2$/$\mathrm{MTP}_2$ inequalities (`isMTP2Dir_mul_pi_prod`,
    `isMTPP2Dir_mul_pi_prod`), the conclusion holds:
    - at the density-pullback level for arbitrary monotone functions (`isMTPP2Dir_comp_monotone`,
      `isMTPP2Dir_comp_monotone'`, `isMTP2Dir_comp_monotone`, `isMTPP2Dir_dir_orderIso_pullback`),
    - for pushforward random vectors under coordinatewise order isomorphisms with inverse
      derivatives (`map_pi_comp_orderIso_withDensity`, `isMTPP2Dir_pushforward_orderIso`,
      `isMTP2Dir_pushforward_orderIso`), and
    - for pushforward random vectors under general (not necessarily surjective) strictly increasing
      differentiable maps with strictly positive derivatives such as $\exp$ or $\arctan$
      (`map_pi_comp_strictMono_withDensity`, `isMTPP2Dir_pushforward_strictMono`,
      `isMTP2Dir_pushforward_strictMono`), all in
      [`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean).

### Minor Editorial Notes on Compiled Text

- **Proposition 4 proof (`Total_positivity.tex:184–186`)**: For distinct coordinates $i \ne j$ with
  $k = \max\{i, j\}$, the proof writes $h(\alpha \mathbf{x}) h(\alpha \mathbf{x}') \ge
  h(\alpha \mathbf{x}'^{k-1}) h(\alpha \mathbf{x}^{k-1})$; since $i \ne j$ in $\{1, \dots, d\}$,
  $k \ge 2$ so $1 \le k - 1 \le d - 1$ is in range.
- **Proposition 14 statement (`Total_positivity.tex:420`)**: Having defined $D_1 = X_{(1)}$ and
  $D_i = X_{(i)} - X_{(i-1)}$ ($i = 2, \dots, d$), the sentence states that
  "$D_{(1)}, D_{(2)}, \dots, D_{(d)}$ are CIS" (a typographical parenthesization for the spacings
  $D_1, D_2, \dots, D_d$ themselves, as used throughout the proof at
  `Total_positivity.tex:423–438`).

## Source & Attribution

- **Title**: *Total positivity and dependence of order statistics*
- **Author(s)**: Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores
- **Copyright**: Copyright © 2025 Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores
  (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2501.08939> (`arXiv:2501.08939` (`v1`)); DOI:
  [`10.3934/math.20231570`](https://doi.org/10.3934/math.20231570); *AIMS Mathematics*, volume 8,
  number 12 (2023), 30717–30730
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint,
  translating the definitions, lemmas, propositions, theorems, and proofs into Lean 4 and
  supplying sharpened hypotheses and explicit counterexamples where needed (see
  `## Formalization Notes`). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Scope and Module Structure

- **Module root & namespace**: [`Papers/arxiv_2501_08939/`](Papers/arxiv_2501_08939/)
  (imported directly via concrete leaf modules `Papers.arxiv_2501_08939.*`, with all paper
  declarations inside `namespace Papers.arxiv_2501_08939`).
- **Axioms and completeness**: Every formalizable definition, equation, proposition, and theorem in
  `Total_positivity.tex` (`arXiv:2501.08939v1`, Sections 2–4) is
  formalized completely in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero extra axioms. Statement repairs and hypothesis
  clarifications across Sections 3–4 are documented with compiling counterexamples on genuine
  carriers in `## Formalization Notes` and
  [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean).

### Paper Modules (`Papers/arxiv_2501_08939/`)

| Module | Source section (`Total_positivity.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`DirectionalMTP2Defs.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Defs.lean) | Section 3 (Defs. 1–2, Props. 1–2, Thm. 3, Prop. 4, lines 109–187) | `IsSignDirection`, `dirMul`, `IsMTPP2Dir` (Def. 1), `isMTPP2Dir_neg_iff` (Prop. 1), `isMTPP2Dir_iff_isPairwiseTP2_dirMul`, `isMTPP2Dir_iff_isMTPP2Dir_one` (Prop. 2), `IsMTP2Dir` (Def. 2), `isMTP2Dir_implies_isMTPP2Dir`, `isMTP2Dir_iff_isMTPP2Dir_of_pos`, `isMTP2Dir_iff_isMTPP2Dir_of_prodSupport` (Thm. 3), `cutUpper`, `cutLower`, `isMTP2Dir_implies_cut_ineq`, `cut_ineq_implies_isMTPP2Dir`, `isMTP2Dir_iff_cut_ineq_of_pos`, `isMTP2Dir_iff_cut_ineq_of_prodSupport` (Prop. 4) |
| [`DirectionalMTP2Properties.lean`](Papers/arxiv_2501_08939/DirectionalMTP2Properties.lean) | Section 3 (Props. 5–10, lines 189–330) | `dirJointSurvival`, `isMTP2Dir_implies_dirJointSurvival_isMTPP2One`, `isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_pos`, `isMTPP2Dir_implies_dirJointSurvival_isMTPP2One_of_prodSupport` (Prop. 5), `marginalDrop`, `marginalSubvec`, `isMTP2Dir_marginalDrop`, `isMTP2Dir_marginalSubvec`, `isMTPP2Dir_marginalDrop_of_pos`, `isMTPP2Dir_marginalSubvec_of_pos`, `isMTPP2Dir_marginalDrop_of_prodSupport`, `isMTPP2Dir_marginalSubvec_of_prodSupport` (Prop. 6), `isMTP2Dir_append_mul`, `isMTPP2Dir_append_mul` (Prop. 7), `isMTP2Dir_pi_prod`, `isMTPP2Dir_pi_prod` (Prop. 8), `isMTP2Dir_comp_monotone`, `isMTPP2Dir_comp_monotone`, `isMTPP2Dir_comp_monotone'`, `isMTPP2Dir_dir_orderIso_pullback`, `map_pi_comp_orderIso_withDensity`, `isMTPP2Dir_pushforward_orderIso`, `isMTP2Dir_pushforward_orderIso`, `map_pi_comp_strictMono_withDensity`, `isMTPP2Dir_pushforward_strictMono`, `isMTP2Dir_pushforward_strictMono` (Prop. 9), `isMTP2Dir_kernelMixture`, `isMTPP2Dir_kernelMixture` (Prop. 10) |
| [`OrderStatPLRDAndCIS.lean`](Papers/arxiv_2501_08939/OrderStatPLRDAndCIS.lean) | Section 4 (Eqs. (4.1)–(4.2), Defs. 3–5, Props. 12–13, lines 332–418) | `orderStatPairDensity_eq_paper_formula` (Eq. (4.1)), `orderStatInitDensity_eq_paper_formula` (Eq. (4.2)), `IsPLRD`, `orderStatPairDensity_isTotallyPositiveTwo`, `orderStat_isPLRD` (Prop. 12), `setLIntegral_Ici_survivalFun_pow_mul_density`, `orderStatVec_isCondIncInSeq` (Prop. 13) |
| [`OrderStatSpacingsDependence.lean`](Papers/arxiv_2501_08939/OrderStatSpacingsDependence.lean) | Section 4 (Props. 11 & 14, lines 369–384, 420–439) | `betaTailPoly`, `monotoneOn_betaTailPoly`, `orderStatDiff_isPosRegressionDep_of_isDFR`, `orderStatDiff_isPosRegressionDep_of_isDFR_on_Ici` (Prop. 11), `orderStatSpacing`, `orderStatSpacing_isCondIncInSeq_of_isDFR`, `orderStatSpacing_isCondIncInSeq_of_isDFR_on_Ici` (Prop. 14) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2501_08939/ErrataCounterexamples.lean) | Sections 3 & 4 counterexamples (Thm. 3, Props. 4–6, 9, 11–12, 14) | `exists_isMTPP2Dir_and_not_isMTP2Dir`, `exists_cut_ineq_and_not_isMTP2Dir`, `exists_probDensity_cut_ineq_and_not_isMTP2Dir`, `exists_dirJointSurvival_isMTPP2_and_not_isMTPP2Dir`, `exists_isMTPP2Dir_and_not_isMTPP2Dir_dirJointSurvival`, `exists_isMTPP2Dir_and_not_isMTPP2Dir_marginalDrop`, `not_isPLRD_self`, `not_global_dfr`, `not_global_dfr_div`, `exists_monotone_pushforward_no_density` |

### Reusable Background Modules (`PaperLib/Statistics/`)

| Module | Mathematical content |
|:--- |:--- |
| `PaperLib/Statistics/Dependence/AhlswedeDaykin.lean` | Ahlswede–Daykin four-functions inequality on finite product measures (`lintegral_pi_mul_le_of_four_functions`) |
| `PaperLib/Statistics/Dependence/TotalPositivity.lean` | Bivariate $\mathrm{TP}_2$ (`IsTotallyPositiveTwo`), pairwise $\mathrm{TP}_2$ (`IsPairwiseTP2`), multivariate $\mathrm{MTP}_2$ (`IsMultivariateTP2`), Karlin–Rinott equivalence for strictly positive functions, and a 3D zero-density counterexample |
| `PaperLib/Statistics/Dependence/TotalPositivityClosure.lean` | Closure of $\mathrm{MTP}_2$ and pairwise $\mathrm{TP}_2$ under marginalization, joint upper-orthant survival functions, independent concatenation, product functions, and $\mathrm{TP}_2$ kernel mixtures |
| `PaperLib/Statistics/Dependence/OrderStatistics.lean` | Positive regression dependence (`IsPosRegressionDep`), conditional increasingness in sequence (`IsCondIncInSeq`), order-statistic joint densities (`orderStatDensity`, `orderStatInitDensity`, `orderStatPairDensity`), and Weyl-chamber simplex integral identities |
| `PaperLib/Statistics/Dependence/OrderStatisticMarginals.lean` | Exact Lebesgue joint laws of initial segments $(X_{(0)}, \dots, X_{(r-1)})$ and bivariate pairs $(X_{(i)}, X_{(j)})$ of i.i.d. order statistics (`map_orderStatVec_init_eq_withDensity`, `map_orderStatVec_pair_eq_withDensity`) |
| `PaperLib/Statistics/Survival/MonotoneHazard.lean` | Decreasing failure rate aging class (`IsDFR`), residual-survival quotient characterization (`isDFR_iff_monotoneOn_div`), and global survival positivity (`survivalFun_pos_of_isDFR`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2501_08939.DirectionalMTP2Defs \
  Papers.arxiv_2501_08939.DirectionalMTP2Properties \
  Papers.arxiv_2501_08939.OrderStatPLRDAndCIS \
  Papers.arxiv_2501_08939.OrderStatSpacingsDependence \
  Papers.arxiv_2501_08939.ErrataCounterexamples
lake exe module-system Papers.arxiv_2501_08939.DirectionalMTP2Defs \
  Papers.arxiv_2501_08939.DirectionalMTP2Properties \
  Papers.arxiv_2501_08939.OrderStatPLRDAndCIS \
  Papers.arxiv_2501_08939.OrderStatSpacingsDependence \
  Papers.arxiv_2501_08939.ErrataCounterexamples
lake exe axioms --module Papers.arxiv_2501_08939.OrderStatSpacingsDependence
lake exe axioms --module Papers.arxiv_2501_08939.ErrataCounterexamples
```
