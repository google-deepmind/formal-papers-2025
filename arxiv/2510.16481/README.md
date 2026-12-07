# Integer Points in Dilates of Polytopes (`arXiv:2510.16481v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shubhangi Saraf and Narmada Varadarajan, *Integer points in dilates of
polytopes* (`arXiv:2510.16481v1`, staged from `main.tex`, dated 2025-10-18), incorporating verified
statement repairs for `Theorem 1`, Case 3b (`main.tex:208, 425–441`) and the accompanying
Hoeffding step (`main.tex:400`) as documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Integer points in dilates of polytopes*
- **Author(s)**: Shubhangi Saraf, Narmada Varadarajan
- **Copyright**: Copyright © 2025 Shubhangi Saraf, Narmada Varadarajan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16481 (`arXiv:2510.16481v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Covered Material

- **Covered material**: All formal definitions and results of Section 2 (`main.tex`, lines
  156–443) inside `namespace Papers.arxiv_2510_16481`: the Hadamard polytope
  $P_{\mathrm{Had}} \subset \mathbb{R}^n$ ($n = 2^m$), the coordinate-zero projection
  $P_0 \subset \mathbb{R}^{n-1}$, `Proposition 1`, the bijection with nonempty affine subspaces of
  $\mathbb{F}_2^m$, `Corollary 1`, and all four dilate regimes of `Theorem 1` (both base-2
  `Real.logb 2` and natural `Real.log` formulations). Section 1 (`main.tex`, lines 96–155)
  consists of motivational background and informal sparse-factorization remarks without formal
  theorem environments.
- **Disclosed formalization notes & repairs**: The formalization of `Theorem 1`, Case 3b (`main.tex:208,
  425–441`) and the accompanying Hoeffding inequality (`main.tex:400`) incorporates verified
  amended statements rather than the false unamended Case 3b bound $(d^{2\varepsilon}/4)^n$:
  - `ErrataCounterexamples` proves an unconditional volume-packing upper bound on
    $|d P_{\mathrm{Had}} \cap \mathbb{Z}^n|$ and exhibits both asymptotic and concrete
    (`m = 18, d = 1048576, ε = 2/5`) counterexamples refuting $(d^{2\varepsilon}/4)^n$, as well
    as a concrete counterexample (`m = 4, c = 4, D = 15, d = 40`) refuting the missing-square
    Hoeffding exponent $-d^2 / (2 c D)$ while satisfying `1 ≤ D ≤ d`, `log^{3/2} n ≤ d < n log n`,
    and `2 c D ≤ d^2 / (2 log n)`.
  - `LargeDilates` and `Main` prove the amended Case 3b lower bounds
    `(d ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m)` and `(d ^ ε / 4) ^ (2 ^ m)` from the corrected
    bounded-differences Hoeffding bound with variance proxy $2 c D^2$, on the $(2^m - 1)$-dimensional
    projected polytope $P_0$.
  - See `## Formalization Notes` below for full details.

## Module Overview

All declarations live in `namespace Papers.arxiv_2510_16481`:

| Source Section (`main.tex`) | Lean Module | Main Results Formalized |
|:--- |:--- |:--- |
| Sec. 2 setup & projection (`156–187, 370–386`) | [HadamardPolytope.lean](Papers/arxiv_2510_16481/HadamardPolytope.lean) | `hadamardEntry`, `hadamardCol`, `hadamardOrthonormalBasis`, `hadamardPolytope`, `isPolytope_hadamardPolytope`, `projZero`, `hadamardProjPolytope`, `isFullDimSimplex_hadamardProjPolytope`, `hadamardIntCard_eq_proj` |
| Proposition 1 & Corollary 1 (`188–199, 214–308`) | [IntegerCharacterization.lean](Papers/arxiv_2510_16481/IntegerCharacterization.lean) | `dotOrthogonal`, `prop1_coordSupp_isSubmodule`, `prop1_integer_points_characterization`, `affineSubspacePoint`, `linearSubspacePoint`, `hadamardIntAffineSubspaceEquiv`, `hadamardIntCard_one_eq_sum_qBinom`, `cor1_hadamardIntCard_bounds`, `cor1_hadamardIntCard_isTheta` |
| Theorem 1, Cases 1–2 (`200–206, 311–366`) | [SmallDilates.lean](Papers/arxiv_2510_16481/SmallDilates.lean) | `hadamardExponent`, `dyadic_finset_sum_zpow_injective`, `eq_of_sum_eq_of_injOn_hadamardExponent`, `thm1_case1_small_dilates`, `thm1_case1_small_dilates_log`, `thm1_case2_intermediate_dilates`, `thm1_case2_intermediate_dilates_log` |
| Theorem 1, Cases 3a–3b repaired (`207–211, 367–443`) | [LargeDilates.lean](Papers/arxiv_2510_16481/LargeDilates.lean) | `discreteHypercube`, `hypercubeLinearForm`, `measureReal_abs_hypercubeLinearForm_gt_le`, `card_hadamardIntPoints_ge_of_hoeffding`, `thm1_case3a_medium_dilates`, `thm1_case3a_medium_dilates_log`, `thm1_case3b_repaired_large_dilates_tight`, `thm1_case3b_repaired_large_dilates` |
| Volume packing & Case 3b / Hoeffding counterexamples (`208, 400, 425–441`) | [ErrataCounterexamples.lean](Papers/arxiv_2510_16481/ErrataCounterexamples.lean) | `hadamardIntCard_upper_bound`, `erratum_case3b_asymptotic_counterexample`, `erratum_case3b_concrete_counterexample`, `erratum_hoeffding_missing_square_counterexample`, `erratum_hoeffding_missing_square_counterexample_ambient` |
| Unified Theorem 1 & simultaneous witnesses (`200–211`) | [Main.lean](Papers/arxiv_2510_16481/Main.lean) | `thm1_repaired`, `thm1_repaired_omega`, `thm1_repaired_log`, `thm1_repaired_log_omega`, `thm1_joint_four_regime_witness`, `thm1_log_joint_four_regime_witness` |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2510_16481.Main Papers.arxiv_2510_16481.ErrataCounterexamples
lake exe module-system Papers.arxiv_2510_16481.Main Papers.arxiv_2510_16481.ErrataCounterexamples
lake exe axioms --module Papers.arxiv_2510_16481.Main --module Papers.arxiv_2510_16481.ErrataCounterexamples
```

## Formalization Notes

This section records verified statement discrepancies identified while formalizing `main.tex`
(*Integer points in dilates of polytopes*, Shubhangi Saraf and Narmada Varadarajan,
`arXiv:2510.16481v1`, source dated 2025-10-18).

### 1. Missing Square in Hoeffding's Inequality for $H_S[D]$ (`main.tex`, lines 400, 404–406, 428–436)

#### Source Statement
In the proof of Case 3 (`main.tex`, lines 386–406), the authors fix a coordinate subset $S$ of size
$c$, a bound $D \in [d]$, and the discrete hypercube $H_S[D] = ([-D, D] \setminus \{0\})^S \times
\{0\}^{[n]\setminus S}$. For a uniform random point $X \in H_S[D]$ and a projected vertex
$v \in V(P_0) \subseteq \{-1, 1\}^{n-1}$, line 400 states
$$
\mathbb{P}(|\langle X, v \rangle| > d) \le 2 e^{-d^2 / (2 c D)},
$$
and lines 404–406 propagate the corresponding union bound $2 n e^{-d^2 / (2 c D)} \le 1/2$ under the
assumption $2 c D \le \frac{d^2}{2 \log n}$. (Line 397 also has the minor typographical slip
$\mathbb{E}|\langle X, v \rangle| = 0$ in place of $\mathbb{E}[\langle X, v \rangle] = 0$.)

#### Discrepancy
Each coordinate $X_i \in [-D, D] \setminus \{0\}$ ranges over an interval of length $2 D$ (bounded
differences of step $2 D$ rather than $\sqrt{2 D}$). Consequently, Hoeffding's inequality gives an
exponent of $-d^2 / (2 c D^2)$ rather than $-d^2 / (2 c D)$, and the union-bound condition
becomes $2 c D^2 \le \frac{d^2}{2 \log n}$ (i.e., $D^2 \le \frac{d^2}{4 c \log n}$).

#### Lean Counterexample
`ErrataCounterexamples.lean` constructs an explicit counterexample on genuine Hadamard carriers
satisfying every standing and local assumption (`c ≤ 2^m - 1`, `1 ≤ D ≤ d`,
`(log n)^{3/2} ≤ d < n log n`, and `2 c D ≤ d^2 / (2 log n)` in both base-2 and natural
logarithm forms):
- [`Papers.arxiv_2510_16481.erratum_hoeffding_missing_square_counterexample`](Papers/arxiv_2510_16481/ErrataCounterexamples.lean) and
  [`Papers.arxiv_2510_16481.erratum_hoeffding_missing_square_counterexample_ambient`](Papers/arxiv_2510_16481/ErrataCounterexamples.lean):
  at $m = 4$ ($n = 16$, $\dim P_0 = 15$), any 4-element subset $S$ ($c = 4$), $D = 15$, $d = 40$,
  and $v = \mathrm{hadamardProjVertex}\ 4\ 0$, the uniform product distribution on $H_S[15]$ assigns
  tail probability
  $$
  \mathbb{P}(|\langle X, v \rangle| > 40) \ge \left(\frac{5}{30}\right)^4 = \frac{1}{1296}
  > 32 e^{-40^2 / (2 \cdot 4 \cdot 15)} > 2 e^{-40^2 / (2 \cdot 4 \cdot 15)},
  $$
  refuting both the per-vertex bound (`main.tex`, line 400) and the union bound (`main.tex`, line 404).

### 2. Case 3b Lower Bound $(d^{2\varepsilon} / 4)^n$ in Theorem 1 (`main.tex`, lines 208 and 425–441)

#### Source Statement
Theorem 1, Case 3b (`main.tex`, line 208) asserts that for $0 < \varepsilon < 1/2$ and
$(n \log n)^{1/2 + \varepsilon} \le d < n \log n$,
$$
|d P_{\mathrm{Had}} \cap \mathbb{Z}^n| \ge \left( \frac{d^{2\varepsilon}}{4} \right)^n.
$$
In lines 428–441, the proof takes $c = n$ and $D = d^{2\varepsilon} / 4$ in the missing-square
condition $D \le \frac{d^2}{4 c \log n}$. (Note also that lines 386 and 429 select a subset $S$
of size $c = n$ inside $P_0 \subset \mathbb{R}^{n-1}$, which only has $n - 1$ ambient coordinates.)

#### Discrepancy
For every fixed $\varepsilon \in (0, 1/2)$, the claimed lower bound $(d^{2\varepsilon} / 4)^n$
exceeds the true number of integer points $|d P_{\mathrm{Had}} \cap \mathbb{Z}^n|$ for all
sufficiently large $m$ (where $n = 2^m$). In fact, shifting unit boxes $[-1/2, 1/2)^{n-1}$ around
each lattice point in $d P_0 \cap \mathbb{Z}^{n-1}$ and packing half of their volume into
$(d + t) P_0$ (with $t = \sqrt{n \log(2n)}$) bounds $|d P_{\mathrm{Had}} \cap \mathbb{Z}^n|$
above by
$$
2 \left( \frac{e \bigl(d + \sqrt{n \log(2n)} + 1\bigr)}{\sqrt{n}} \right)^n.
$$
Whenever $d \approx (n \log n)^{1/2 + \varepsilon}$, this upper bound grows like
$(O(n^{\varepsilon} (\log n)^{1/2 + \varepsilon}))^n$, whereas $(d^{2\varepsilon} / 4)^n$
grows like $(\Omega((n \log n)^{\varepsilon + 2\varepsilon^2}))^n$, which is strictly larger
for every $\varepsilon > 0$ as $n \to \infty$.

#### Lean Counterexamples and Amended Statement
1. **Unconditional packing upper bound**:
   [`Papers.arxiv_2510_16481.hadamardIntCard_upper_bound`](Papers/arxiv_2510_16481/ErrataCounterexamples.lean) establishes the
   volume-packing upper bound for all $m \ge 1$ and $d \in \mathbb{N}$.
2. **Asymptotic counterexample**:
   [`Papers.arxiv_2510_16481.erratum_case3b_asymptotic_counterexample`](Papers/arxiv_2510_16481/ErrataCounterexamples.lean) proves
   that for every $0 < \varepsilon < 1/2$, for all sufficiently large $m$, there exists $d$
   satisfying both the base-2 (`Real.logb 2`) and natural (`Real.log`) range hypotheses
   $(n \log n)^{1/2 + \varepsilon} \le d < n \log n$ while strictly violating
   $|d P_{\mathrm{Had}} \cap \mathbb{Z}^n| \ge (d^{2\varepsilon} / 4)^n$.
3. **Concrete counterexample**:
   [`Papers.arxiv_2510_16481.erratum_case3b_concrete_counterexample`](Papers/arxiv_2510_16481/ErrataCounterexamples.lean) exhibits
   the explicit counterexample $m = 18$ ($n = 2^{18}$), $d = 1048576 = 2^{20}$, and
   $\varepsilon = 2/5$, which satisfies both the $\log_2$ and $\ln$ range hypotheses of Case 3b
   while satisfying
   $$
   |d P_{\mathrm{Had}} \cap \mathbb{Z}^n| < \left( \frac{d^{4/5}}{4} \right)^{2^{18}} = 16384^{2^{18}}.
   $$
4. **Sharp amended bounds**: Taking $c = n - 1$ (on the punctured coordinate space `PuncturedF2 m`)
   and $D = \lfloor d^{\alpha} / 2 \rfloor$ with $\alpha = \frac{2\varepsilon}{1 + 2\varepsilon}$
   satisfies the corrected Hoeffding condition $2 c D^2 \le \frac{d^2}{2 \log n}$ and yields the
   repaired lower bounds
   $$
   |d P_{\mathrm{Had}} \cap \mathbb{Z}^n|
   \ge \left( \frac{d^{2\varepsilon / (1 + 2\varepsilon)}}{4} \right)^n
   \ge \left( \frac{d^{\varepsilon}}{4} \right)^n,
   $$
   formalized in [`Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates_tight`](Papers/arxiv_2510_16481/LargeDilates.lean),
   [`Papers.arxiv_2510_16481.thm1_case3b_repaired_large_dilates`](Papers/arxiv_2510_16481/LargeDilates.lean), their natural-log
   counterparts, and [`Papers.arxiv_2510_16481.thm1_repaired`](Papers/arxiv_2510_16481/Main.lean).
