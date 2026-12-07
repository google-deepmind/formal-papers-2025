# Self-Improving Properties of Weighted Norm Inequalities on Metric Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of
`arXiv:2501.17651v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and no custom axioms, megatheorems, or conditional conjecture hypotheses.

## Formalization Notes

The notes below record one minor indexing discrepancy encountered while formalizing Juha Kinnunen,
Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang, *Self-improving properties of weighted norm
inequalities on metric measure spaces*, `arXiv:2501.17651v1`. All downstream results in the paper
(Lemma 5.5, Lemma 5.6, Theorem 5.11, and Corollary 5.13) hold in full generality once the Whitney
covering is indexed over a countable family.

---

### 1. Countable vs. $\mathbb{N}$-Indexed Whitney Ball Coverings on Disconnected Spaces

- **Source location**: `arXiv:2501.17651v1`, `main.tex`, Section 5, Lemma 5.1 (lines 737–747),
  citing J. Heinonen, P. Koskela, N. Shanmugalingam, and J. T. Tyson, *Sobolev Spaces on Metric
  Measure Spaces*, Proposition 4.1.15.
- **Note**: Under the standing assumptions of Section 2 (lines 392–408) — a metric measure space
  $(X, d, \mu)$ with $\# X \ge 2$, a positive complete Borel measure $\mu$ satisfying
  $0 < \mu(B) < \infty$ on all open balls $B = B(x, r)$ ($r > 0$), and the open-ball doubling
  condition $\mu(2B) \le c_\mu \mu(B)$ ($c_\mu > 1$) — Lemma 5.1 states that for every nonempty
  open subset $\Omega \subset X$ with $X \setminus \Omega \ne \emptyset$, there exist balls
  $B_i = B(x_i, r_i) \subset \Omega$ indexed by $i \in \mathbb{N}$ with
  $r_i = \frac{1}{8}\mathrm{dist}(x_i, X \setminus \Omega)$ such that
  $\Omega = \bigcup_{i=1}^\infty B_i$ and $\sum_{i=1}^\infty \chi_{B_i}(x) \le C(c_\mu)$ for every
  $x \in \Omega$.
  Because Section 2 does not assume connectedness of $X$, a nonempty proper open set $\Omega$ can
  consist of finitely many isolated points, in which case only finitely many positive-radius balls
  are contained in $\Omega$. Indexing such a cover by the infinite set $\mathbb{N}$ forces
  infinitely many balls to contain the same point of $\Omega$, so $\sum_{i=1}^\infty \chi_{B_i}(x)$
  diverges to $+\infty$. In Proposition 4.1.15 of Heinonen–Koskela–Shanmugalingam–Tyson, the
  covering collection is countable (finite or countably infinite) rather than necessarily countably
  infinite.
- **Standing-assumption-compliant Lean counterexample**: Consider $(X, d, \mu) = (\mathbb{Z},
  |\cdot|, \mathrm{count})$, which satisfies `#X ≥ 2`, Borel completeness, Borel regularity with
  $0 < \mu(B) < \infty$ on all open balls of positive radius, and open-ball doubling with
  $c_\mu = 4 > 1$ (`Papers.arxiv_2501_17651.isBorelRegularMetricMeasure_int_count`,
  `Papers.arxiv_2501_17651.isComplete_int_count`, and
  `Papers.arxiv_2501_17651.isOpenBallDoubling_four_int_count` in
  `Papers/arxiv_2501_17651/Preliminaries.lean`). For the nonempty proper open subset
  $\Omega = \{0\} \subset \mathbb{Z}$, every ball $B(x_i, r_i) \subseteq \{0\}$ of positive radius
  $r_i > 0$ must have $x_i = 0$ and $0 \in B(x_i, r_i)$, so
  $\sum_{i=0}^\infty \mathbf{1}_{B(x_i, r_i)}(0) = +\infty$; this is proved in
  `Papers.arxiv_2501_17651.not_exists_nat_whitneyBallCover_int_singleton_zero`
  (`Papers/arxiv_2501_17651/WhitneyTruncation.lean`).
- **Sharp amended statements**:
  1. Indexing over a countable set of centers in $\Omega$ holds unconditionally on every open-ball
     doubling Borel-regular metric measure space with explicit overlap bound $c_\mu^4$:
     `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_whitneyBallCover`
     (`Papers/arxiv_2501_17651/WhitneyTruncation.lean`), instantiated on $\Omega = \{0\} \subset
     \mathbb{Z}$ in `Papers.arxiv_2501_17651.nonempty_whitneyBallCover_int_singleton_zero`.
  2. Whenever $X$ is connected (`[ConnectedSpace X]`), the set of Whitney centers is automatically
     countably infinite (`Papers.arxiv_2501_17651.WhitneyBallCover.infinite_centers`), and the
     literal $\mathbb{N}$-indexed formulation holds verbatim with overlap bound $c_\mu^4$:
     `Papers.arxiv_2501_17651.IsOpenBallDoubling.exists_nat_whitneyBallCover_of_connectedSpace`
     (`Papers/arxiv_2501_17651/WhitneyTruncation.lean`).

## Source & Attribution

- **Title**: *Self-improving properties of weighted norm inequalities on metric measure spaces*
- **Authors / Creators**: Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang
- **Source**: `arXiv:2501.17651v1` (29 January 2025), https://arxiv.org/abs/2501.17651
- **Copyright**: Copyright © 2025 Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun
  Yang (retained under the source license).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Pursuant to Section 5 of `CC BY 4.0`,
  the source work is provided as-is without warranties of any kind (see the license disclaimer of
  warranties and limitation of liability).
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2501_17651.lean` and
  `Papers/arxiv_2501_17651/*.lean`) together with `README.md` constitute an
  AI-generated formal mathematical adaptation of `arXiv:2501.17651v1` in the Lean 4 theorem prover.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or
  their institutions.

## Mathematical Scope

Every definition, lemma, theorem, and corollary in Sections 1–5 of `arXiv:2501.17651v1` is
formalized on genuine metric-measure carriers (`PseudoMetricSpace` / `MetricSpace`,
`MeasureTheory.Measure`, `MeasureTheory.IsBorelRegularMetricMeasure`, `MeasureTheory.MemLp`, and
`TauCeti.uncenteredMaximalFunction`):

- Following the central methodological contribution of `arXiv:2501.17651v1`, the self-improvement
  of weighted maximal inequalities and Muckenhoupt $A_p$ weights ($1 < p < \infty$) is proved
  **directly** from a bounded-overlap Whitney ball covering, a Calderón–Zygmund-style maximal
  truncation $f_t$, Tonelli's theorem on $(t_0, \infty) \times X$, absorption, and Fatou's lemma —
  without using reverse Hölder inequalities.
- All quantitative dependence claims of the form $C = C(c_\mu, p, [w]_{A_p})$ and
  $\varepsilon = \varepsilon(c_\mu, p, C_1)$ are realized by explicit pure-real functions of the
  stated scalar parameters alone, independent of the ambient space $X$, measure $\mu$, weight $w$,
  and test function $f$.
- Joint intended-domain satisfiability and non-triviality are verified on $(\mathbb{R},
  \mathrm{volume})$ with the non-constant singular power weight
  $w(x) = |x|^{1/2} \in A_2(\mathbb{R}) \setminus A_{3/2}(\mathbb{R})$ (forcing
  $0 < \varepsilon < 1/2$) and the non-$A_2$ metric weight $w(x) = |x|$, as well as on the
  unbounded discrete doubling space $(\mathbb{Z}, |\cdot|, \mathrm{count})$.

## Section-to-Module Mapping

| Source Section (`arXiv:2501.17651v1`) | Source Items | Lean Module | Key Declarations (`namespace Papers.arxiv_2501_17651`) |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Equivalence of `(A)`, `(B)`, `(C)` | `Papers/arxiv_2501_17651/SelfImprovement.lean` | `tfae_weighted_maximal_muckenhoupt` |
| Section 2 | Standing metric-measure setup, open-ball doubling (2.1), separability, bounded support, open-ball Lebesgue differentiation | `Papers/arxiv_2501_17651/Preliminaries.lean` | `IsOpenBallDoubling`, `IsOpenBallDoubling.separableSpace`, `HasBoundedSupport`, `IsOpenBallDoubling.ae_enorm_le_uncenteredMaximalFunction`, `isOpenBallDoubling_two_real_volume`, `isOpenBallDoubling_four_int_count` |
| Section 3 | Definition 3.1, Definition 3.3, $A_p \subseteq A_q$, Lemma 3.5, Lemma 3.6, Lemma 3.7 | `Papers/arxiv_2501_17651/MuckenhouptWeights.lean` | `IsMetricWeight`, `metricWeightMeasure`, `IsDoublingWeightWith`, `apCharacteristic`, `IsMuckenhouptApWeight`, `IsMuckenhouptApWeight.mono_exponent`, `isMuckenhouptApWeight_dual_iff`, `setLAverage_le_apCharacteristic_mul_weighted`, `IsMuckenhouptApWeight.isDoublingWeightWith` |
| Section 4 | Definition 4.1, Lemma 4.2, Lemma 4.4, Theorem 4.5 | `Papers/arxiv_2501_17651/MaximalEstimates.lean` | `weightedUncenteredMaximal`, `isMuckenhouptApWeight_of_boundedSupport_bound`, `doublingMaximalConst`, `eLpNorm_weightedUncenteredMaximal_le`, `lernerMaximalConst`, `lintegral_uncenteredMaximalFunction_rpow_le_of_isMuckenhouptApWeight` |
| Section 5 (Part 1) | Lemma 5.1, superlevel set $E_t$ and Whitney truncation (5.4), Lemma 5.5 | `Papers/arxiv_2501_17651/WhitneyTruncation.lean` | `whitneyRadius`, `WhitneyBallCover`, `IsOpenBallDoubling.exists_whitneyBallCover`, `IsOpenBallDoubling.exists_nat_whitneyBallCover_of_connectedSpace`, `not_exists_nat_whitneyBallCover_int_singleton_zero`, `maxSuperlevelSet`, `whitneyTruncation`, `IsOpenBallDoubling.ae_whitneyTruncation_le`, `IsOpenBallDoubling.uncenteredMaximalFunction_le_mul_whitneyTruncation` |
| Section 5 (Part 2) | Lemma 5.6, Theorem 5.11, Corollary 5.13, power-weight benchmarks | `Papers/arxiv_2501_17651/SelfImprovement.lean` | `selfImproveExp`, `selfImproveConst`, `exists_selfImprove_boundedSupport`, `apSelfImproveExp`, `apSelfImproveConst`, `IsMuckenhouptApWeight.exists_selfImprove`, `exists_selfImprove_of_boundedSupport_bound`, `exists_selfImprove_realAbsSqrt` |

The root umbrella module `Papers/arxiv_2501_17651.lean` (`Papers.arxiv_2501_17651`) re-exports all
five submodules.

## Verification

```bash
lake build
lake exe runLinter --no-build
```
