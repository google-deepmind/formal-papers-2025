# Extensions of the truncated pentagonal number theorem (`arXiv:2504.04697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell's paper *Extensions of the truncated pentagonal number
theorem*, `arXiv:2504.04697v1`, proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `main.tex`
(`arXiv:2504.04697v1`, licensed under CC BY 4.0). Standard $q$-series standing assumptions
($\lVert q \rVert < 1$, $q \ne 0$, and non-pole hypotheses such as $(q^m; q)_\infty \ne 0$) are made
explicit directly in theorem signatures and are not listed here.

### 1. Missing Convergence Bound $\lVert q^{r k + m} \rVert < 1$ in Complex-Parameter Families (`main.tex`, `arXiv:2504.04697v1`, lines 292–305, 388–432)

- **Source statement**: Theorem 3 (`\label{theoreminfinite}`, lines 292–305) states that
  $$
  \frac{1}{(q^m; q)_\infty} \sum_{j = 0}^{k - 1} (-1)^j q^{j (5 j + 2 m - 1) / 2}
  \frac{(q^m; q^2)_j (q^{m + 1}; q^2)_j}{(q; q)_j} \, p(j)
  = 1 + (-1)^{k - 1} \sum_{n = 1}^\infty \frac{q^{\binom{k}{2} + (2 k + m) n}}{(q; q)_n}
  \begin{bmatrix} n - 1 \\ k - 1 \end{bmatrix}_q
  $$
  holds for positive integers $k$ and arbitrary $m \in \mathbb{C}$, and likewise lines 388–406
  ($\rho(k) = 3k + m$) and lines 407–432 ($\rho(k) = 4k + m$) leave $m \in \mathbb{C}$ unconstrained.
- **Note**: For negative $\mathrm{Re}(m)$ with $\lvert q^{r k + m} \rvert \ge 1$, the
  right-hand infinite series diverges even when $0 < \lvert q \rvert < 1$ and $(q^m; q)_\infty \ne 0$,
  whereas the left-hand side is a finite sum.
- **Counterexample (`Papers.arxiv_2504_04697.erratum_theoreminfinite_counterexample`)**:
  In [`SectionInfinite.lean`](Papers/arxiv_2504_04697/SectionInfinite.lean), taking $q = 1 / 2 \in \mathbb{C}$, $k = 1$, and
  $m = -5 / 2$ gives $0 < \lVert q \rVert < 1$ and $(q^m; q)_\infty \ne 0$ (since $2^{5/2 - n} \ne 1$
  for every $n \in \mathbb{N}$), yet
  $$
  \sum_{n = 1}^\infty \frac{(1 / 2)^{(2 \cdot 1 - 5 / 2) n}}{(1 / 2; 1 / 2)_n}
  \begin{bmatrix} n - 1 \\ 0 \end{bmatrix}_{1/2}
  = \sum_{n = 1}^\infty \frac{2^{n / 2}}{(1 / 2; 1 / 2)_n}
  $$
  fails to converge (`¬ Summable`).
- **Amended formalization**: [`theoreminfinite_mul`](Papers/arxiv_2504_04697/SectionInfinite.lean),
  [`theoreminfinite`](Papers/arxiv_2504_04697/SectionInfinite.lean), [`truncated_three_k_add_m`](Papers/arxiv_2504_04697/SectionInfinite.lean), and
  [`truncated_four_k_add_m`](Papers/arxiv_2504_04697/SectionInfinite.lean) include the sharp convergence hypothesis
  $\lVert q^{r k + m} \rVert < 1$ (and $(q^m; q)_\infty \ne 0$ in the reciprocal form, with
  denominator-cleared versions requiring no nonvanishing of $(q^m; q)_\infty$). Notice also that the
  $k \to \infty$ limit (`hasSum_theoreminfinite_limit`) holds for all $m \in \mathbb{C}$ since for
  any fixed $m$ the condition $\lVert q^{2 k + m} \rVert < 1$ is satisfied once $k$ is sufficiently
  large.

### 2. Typographical Finite Upper Summation Limit in the $k \to \infty$ Limit Display (`main.tex`, `arXiv:2504.04697v1`, lines 237–239)

- **Source statement**: Immediately after Theorem 1, lines 237–239 read:
  > Setting $k \to \infty$, we obtain that
  > $$\sum_{j = 0}^{k - 1} (-1)^j q^{\frac{j (3 j - 1)}{2}} (1 + q^j) = 1 + (q; q)_\infty,$$
- **Note**: The upper summation index is printed as $k - 1$ rather than $\infty$; as written,
  the left-hand side depends on $k$ and differs from $1 + (q; q)_\infty$.
- **Counterexample (`Papers.arxiv_2504_04697.erratum_naturalreplace_limit_counterexample`)**:
  In [`SectionNew.lean`](Papers/arxiv_2504_04697/SectionNew.lean), for $q = 1 / 2 \in \mathbb{R}$ and $k = 1$, the literal
  finite sum evaluates to
  $$
  \sum_{j = 0}^{0} (-1)^j (1 / 2)^{j (3 j - 1) / 2} (1 + (1 / 2)^j) = 2,
  $$
  whereas $(1 / 2; 1 / 2)_\infty \le 1 / 2$ implies $1 + (1 / 2; 1 / 2)_\infty < 2$.
- **Amended formalization**: [`hasSum_naturalreplace_limit`](Papers/arxiv_2504_04697/SectionNew.lean) and
  [`tsum_naturalreplace_limit`](Papers/arxiv_2504_04697/SectionNew.lean) prove the infinite-series limit over
  $j \in \mathbb{N}$:
  $\sum_{j = 0}^\infty (-1)^j q^{j (3 j - 1) / 2} (1 + q^j) = 1 + (q; q)_\infty$ for
  $\lVert q \rVert < 1$.

## Source & Attribution

- **Title**: *Extensions of the truncated pentagonal number theorem*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2025 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04697 (`arXiv:2504.04697v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical definitions, $q$-Zeilberger recurrences, and truncated pentagonal theorem
identities from Sections 1–3 of `arXiv:2504.04697v1` are formalized on canonical Mathlib, TauCeti,
and PaperLib $q$-series types (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`,
`QAnalogue.qInt`, `QAnalogue.qBinom`, `QCalculus.complexQPochhammer`, and
`PaperLib.NumberTheory.QSeries.TruncatedPentagonal`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) only. Section 4 (`Conclusion`) contains narrative discussion only
and introduces no formal theorems.

Two statements in the source preprint require minor side conditions or bound repairs documented in
`## Formalization Notes`: the complex-parameter truncation families in Section 3 include the
convergence hypothesis $\lVert q^{r k + m} \rVert < 1$ (plus $(q^m; q)_\infty \ne 0$ for the
reciprocal prefactor), and the post-Theorem 1 limit display replaces the typographical upper index
$k - 1$ with an infinite sum over $\mathbb{N}$. Both denominator-cleared identities (requiring no
nonvanishing assumption on $(q^m; q)_\infty$) and quotient forms are provided, and Section 2's main
theorems also cover $q = 0$.

## Section-to-Module Mapping

| Source location (`main.tex`, `arXiv:2504.04697v1`) | Formalization module | Main Lean declarations (`Papers.arxiv_2504_04697`) |
|:--- |:--- |:--- |
| Section 1 (`lines 58–140`): Euler pentagonal forms (`displayEuler`, `equivEuler`), Andrews–Merca, Kolitsch, Yao, Schlosser–Zhou, Xia–Yee–Zhao | [`Preliminaries.lean`](Papers/arxiv_2504_04697/Preliminaries.lean) | `sum_euler_pentagonal_partial`, `hasSum_euler_pentagonal_equiv`, `euler_pentagonal_display`, `andrews_merca_identity`, `kolitsch_identity`, `yao_identity`, `schlosser_zhou_identity`, `xia_yee_zhao_identity` |
| Section 2 (`\label{sectionNew}`, `lines 141–282`): $q$-Zeilberger certificate, base cases $f(1), f(2)$, partial fractions, Theorems 1–2, $k \to \infty$ limit | [`SectionNew.lean`](Papers/arxiv_2504_04697/SectionNew.lean) | `naturalreplaceF`, `naturalreplaceP1`, `naturalreplaceP2`, `naturalreplaceP3`, `naturalreplaceR`, `qZeilberger_naturalreplace`, `f1_naturalreplace`, `f2_naturalreplace`, `naturalreplace`, `hasSum_naturalreplace_limit`, `erratum_naturalreplace_limit_counterexample`, `anothernatural` |
| Section 3 (`\label{sectionInfinite}`, `lines 283–433`): $q$-Zeilberger certificate and truncation families for $\rho(k) = 2k + m$, $3k + m$, $4k + m$ | [`SectionInfinite.lean`](Papers/arxiv_2504_04697/SectionInfinite.lean) | `theoreminfiniteF`, `qZeilberger_theoreminfinite`, `theoreminfinitePoly`, `theoreminfinite_mul`, `theoreminfinite`, `hasSum_theoreminfinite_limit`, `truncated_three_k_add_m`, `truncated_four_k_add_m`, `erratum_theoreminfinite_counterexample` |
| General $r$-parameter truncated pentagonal infrastructure | [`TruncatedPentagonal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/TruncatedPentagonal.lean) | `QSeries.pentagonalTruncPoly`, `QSeries.qPochhammer_prod_fin_pow`, `QSeries.truncatedPentagonalTerm`, `QSeries.qPochhammer_mul_sum_kolitsch_eq_sum_truncatedPentagonalTerm`, `QSeries.sum_truncatedPentagonalTerm_eq_mul`, `QSeries.hasSum_truncatedPentagonalTerm` |

## Build & Verification

- `lake build PaperLib.NumberTheory.QSeries`
- `lake exe runLinter --no-build PaperLib.NumberTheory.QSeries`
- `lake exe module-system 'Papers.arxiv_2504_04697' PaperLib.NumberTheory.QSeries`
- `lake exe axioms --module 'Papers.arxiv_2504_04697'`
