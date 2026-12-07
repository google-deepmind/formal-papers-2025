# Degenerate Sheffer-Type Polynomials and Degenerate Sheffer Polynomials Associated with a Random Variable

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Taekyun Kim, Dae San Kim
- **arXiv**: `arXiv:2507.20167v1` (https://arxiv.org/abs/2507.20167)
- **Source**: `TK_Kim_136.tex`
- **Lean root module**: `Papers.arxiv_2507_20167` (`Papers/arxiv_2507_20167.lean`)

## Scope

This formalization covers all definitions, propositions, corollaries, theorems, and Section 4 limiting remarks in `TK_Kim_136.tex` (`arXiv:2507.20167v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Polynomials and generating series**: Formal generating series are formalized over `PowerSeries` (`R⟦X⟧`) for arbitrary commutative $\mathbb{Q}$-algebras (and `BinomialRing`s where $(x)_{n,\lambda}$ is defined), paired with real-analytic convergent generating functions at $t = 0$ via `AnalyticAt` and `HasSum`.
- **Probabilistic Sheffer polynomials**: Associated degenerate Sheffer polynomials $S_{n,\lambda}^Y(x)$ are formalized on general probability spaces `(Ω, P)` under the MGF neighborhood condition `0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)` (Eq. (24)), and specialized to `MeasureTheory.pdf.IsUniform Y (Set.Icc 0 1) P volume` ($U[0,1]$), `ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P` ($\mathrm{Ber}(1/2)$), and i.i.d. partial sums $Y^{(m)}$ (`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`).

## Section-to-Module Mapping

| Source Section & Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1 & Sec. 2 (Eqs. (1)–(10)): Degenerate Bernoulli & Euler polynomials $\beta_{n,\lambda}(x)$, $\mathcal{E}_{n,\lambda}(x)$, limits $\lambda \to 0$ | `Papers.arxiv_2507_20167.DegenerateBernoulliEuler` | `degenerateEuler`, `degenerateEulerNum`, `degenerateEuler_eq_sum_choose`, `degenerateEuler_add`, `degenerateEuler_add_one_add`, `tendsto_degenerateEuler_zero`, `eventually_hasSum_degenerateEuler` |
| Sec. 2 (Eqs. (11)–(17)): Higher-order $\beta_{n,\lambda}^{(a)}(x)$, $\mathcal{E}_{n,\lambda}^{(a)}(x)$, classical EGFs, Prop. 2.1, Cor. 2.2, Thms. 2.3–2.4 | `Papers.arxiv_2507_20167.HigherOrderDegenerate` | `degenerateBernoulliOrder`, `degenerateEulerOrder`, `eventually_hasSum_bernoulliOrderPoly`, `eventually_hasSum_eulerOrderPoly`, `degenerateBernoulliOrder_add_order`, `degenerateEulerOrder_add_order`, `degenerateBernoulliOrder_add`, `degenerateEulerOrder_add`, `degenerateBernoulliOrder_add_one_sub`, `degenerateEulerOrder_add_one_add`, `degenerateBernoulli_eq_half_mul_add_sum_choose_degenerateEuler` |
| Sec. 2 (Eqs. (18)–(23)): Degenerate Sheffer-type polynomials $T_{n,\lambda}^{(a,b)}(x)$, Prop. 2.5, Thms. 2.6–2.8 | `Papers.arxiv_2507_20167.DegenerateShefferType` | `degenerateShefferType`, `degenerateShefferType_add`, `degenerateShefferType_eq_sum_choose`, `degenerateShefferType_eq_sum_choose_degenerateBernoulli`, `degenerateShefferType_eq_sum_choose_degenerateEuler`, `two_pow_mul_degenerateBernoulli_half`, `degenerateShefferType_add_one_sub` |
| Sec. 3 (Eqs. (24)–(32)): Degenerate Sheffer polynomials $S_{n,\lambda}^Y(x)$ & Thms. 3.1–3.4 | `Papers.arxiv_2507_20167.DegenerateShefferRV` | `zero_mem_interior_integrableExpSet_iff`, `degExpMomentSeries`, `degenerateShefferRV`, `eventually_hasSum_degenerateShefferRV`, `integral_degenerateShefferRV_add`, `degenerateShefferRV_add_rv`, `degenerateShefferRV_eq_sum_choose`, `degenerateShefferRV_uniform`, `degenerateShefferRV_bernoulliHalf` |
| Sec. 3 (Eqs. (33)–(50)): i.i.d. sums $Y^{(m)}$, Thms. 3.5–3.11 | `Papers.arxiv_2507_20167.DegenerateShefferIdentities` | `rvPartialSum`, `integral_degenerateShefferRV_sum_add`, `integral_degenerateShefferRV_sum_add_sub`, `degenerateShefferRV_sum_uniform`, `integral_degenerateBernoulliOrder_sum_uniform`, `degenerateShefferRV_sum_bernoulliHalf`, `integral_degenerateShefferRV_sum_bernoulliHalf`, `integral_degenerateShefferType_add_bernoulliHalf`, `degenerateShefferType_sub_one_right`, `degenerateShefferType_eq_sub_one_right_sub`, `sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder`, `degenerateBernoulliOrder_add_eq_sum_degenerateEuler`, `degenerateEulerOrder_add_eq_sum_degenerateBernoulli` |
| Sec. 4 (Eq. (51)): Volkenborn-integral specialization & $\lambda \to 0$ limit | `Papers.arxiv_2507_20167.DegenerateShefferIdentities` | `eventually_hasSum_degenerateShefferRV_uniform`, `tendsto_degenerateShefferRV_uniform_zero`, `exists_degenerateShefferRV_probability_witness` |

## Formalization Notes

Three typographical index discrepancies in `arXiv:2507.20167v1` (`TK_Kim_136.tex`, lines 396, 467, and 530/536) are documented below with compiling Lean counterexamples (satisfying all standing hypotheses, including $\lambda \neq 0$) and repaired theorem statements.

Source file: `TK_Kim_136.tex` (`arXiv:2507.20167v1`).

### 1. Theorem 3.2, second display (`TK_Kim_136.tex`, line 396)

- **Printed statement**:
  $$S_{1,\lambda}^{Y_1}(x) = \sum_{k=0}^{n} \binom{n}{k} S_{k,\lambda}^{Y_1}(0)(x)_{n-k,\lambda}.$$
- **Discrepancy**: The left-hand side carries index $1$ instead of $n$. In Eq. (28) (`line 384`) and in the specialization $y = 0$, $Y_2 = 0$ of the first display of Theorem 3.2 (`line 392`), the left-hand side is $S_{n,\lambda}^{Y_1}(x)$.
- **Counterexample** (`Papers.arxiv_2507_20167.erratum_theorem_3_2_second_display_counterexample` in `Papers/arxiv_2507_20167/DegenerateShefferIdentities.lean`): On $(\mathbb{R}, \mathrm{Ber}(1/2))$ (`bernoulliHalfMeasure`) with non-degenerate $Y_1 = \mathrm{id}$, $\lambda = 1 \neq 0$, $x = 2$, and $n = 0$, all standing hypotheses hold and the printed left-hand side evaluates to $S_{1,1}^{Y_1}(2) = \mathcal{E}_{1,1}(2) = 3/2$, whereas the right-hand side evaluates to $1$.
- **Repaired statement** (`Papers.arxiv_2507_20167.degenerateShefferRV_eq_sum_choose` in `Papers/arxiv_2507_20167/DegenerateShefferRV.lean`):
  $$S_{n,\lambda}^{Y_1}(x) = \sum_{k=0}^{n} \binom{n}{k} S_{k,\lambda}^{Y_1}(0)(x)_{n-k,\lambda}.$$

### 2. Theorem 3.6, left-hand side (`TK_Kim_136.tex`, line 467)

- **Printed statement**: For $n \ge 0$, $Y \sim U[0,1]$, and integers $m \ge l \ge 0$,
  $$\sum_{k=0}^{n}\frac{\binom{n}{k}}{\binom{n-k+m}{m}}\lambda^{n-k}S_{1}(n-k+m,m)E\bigg[\beta_{n,\lambda}^{(m)}\bigg(x+Y^{(l)}\bigg)\bigg] = \sum_{k=0}^{n}\frac{\binom{n}{k}}{\binom{n-k+m-l}{m-l}}\lambda^{n-k}S_{1}(n-k+m-l,m-l)\beta_{k,\lambda}^{(m-l)}(x).$$
- **Discrepancy**: Inside the left-hand sum over $k$, the polynomial degree is printed as $n$ instead of $k$ (whereas Theorem 3.5 on `line 451` gives $S_{n,\lambda}^{Y^{(m)}}(z) = \sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{n-k+m}{m}} \lambda^{n-k} S_1(n-k+m,m) \beta_{k,\lambda}^{(m)}(z)$).
- **Counterexample** (`Papers.arxiv_2507_20167.erratum_theorem_3_6_lhs_counterexample` in `Papers/arxiv_2507_20167/DegenerateShefferIdentities.lean`): For an i.i.d. sequence $Y_j \sim U[0,1]$ on the product probability space $\mathbb{N} \to \mathbb{R}$, at $n = 1$, $m = 1$, $l = 1$, $\lambda = 1 \neq 0$, and $x = 1$, all standing hypotheses hold and the printed left-hand side evaluates to $3/4$, whereas the right-hand side evaluates to $1$.
- **Repaired statement** (`Papers.arxiv_2507_20167.integral_degenerateBernoulliOrder_sum_uniform` in `Papers/arxiv_2507_20167/DegenerateShefferIdentities.lean`):
  $$\sum_{k=0}^{n}\frac{\binom{n}{k}}{\binom{n-k+m}{m}}\lambda^{n-k}S_{1}(n-k+m,m)E\bigg[\beta_{k,\lambda}^{(m)}\bigg(x+Y^{(l)}\bigg)\bigg] = \sum_{k=0}^{n}\frac{\binom{n}{k}}{\binom{n-k+m-l}{m-l}}\lambda^{n-k}S_{1}(n-k+m-l,m-l)\beta_{k,\lambda}^{(m-l)}(x).$$

### 3. Theorem 3.10 (`TK_Kim_136.tex`, line 530, and Eq. (44), line 536)

- **Printed statement**: For $n \ge 0$ and $a, b \in \mathbb{R}$,
  $$\sum_{k=0}^{n}\binom{n}{k}\beta_{n,\lambda}^{(a)}(x)\mathcal{E}_{n-k,\lambda}^{(b-1)}(y)=\sum_{k=0}^{n}\binom{n}{k}\bigg[\beta_{n,\lambda}^{(a)}(x)+\frac{k}{2}\beta_{k-1,\lambda}^{(a-1)}(x)\bigg]\mathcal{E}_{n-k,\lambda}^{(b)}(y).$$
- **Discrepancy**: In both sums over $k$, the first higher-order degenerate Bernoulli polynomial has degree printed as $n$ instead of $k$ (whereas Eq. (43) on `lines 522–524` and Eq. (45) on `line 540` carry $\beta_{k,\lambda}^{(a)}(x)$).
- **Counterexample** (`Papers.arxiv_2507_20167.erratum_theorem_3_10_counterexample` in `Papers/arxiv_2507_20167/DegenerateShefferIdentities.lean`): At $n = 1$, $a = 1$, $b = 1$, $\lambda = 1 \neq 0$, $x = 0$, and $y = 0$, the standing hypothesis $\lambda \neq 0$ holds and the printed left-hand side evaluates to $0$, whereas the printed right-hand side evaluates to $1/2$.
- **Repaired statement** (`Papers.arxiv_2507_20167.sum_choose_degenerateBernoulliOrder_mul_degenerateEulerOrder` in `Papers/arxiv_2507_20167/DegenerateShefferIdentities.lean`):
  $$\sum_{k=0}^{n}\binom{n}{k}\beta_{k,\lambda}^{(a)}(x)\mathcal{E}_{n-k,\lambda}^{(b-1)}(y)=\sum_{k=0}^{n}\binom{n}{k}\bigg[\beta_{k,\lambda}^{(a)}(x)+\frac{k}{2}\beta_{k-1,\lambda}^{(a-1)}(x)\bigg]\mathcal{E}_{n-k,\lambda}^{(b)}(y).$$

## Source & Attribution

- **Title**: *Degenerate Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2025 Taekyun Kim and Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20167 (`arXiv:2507.20167v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors, copyright holders, or arXiv is implied.
