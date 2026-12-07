# On a Formula of the $q$-Series ${}_{2k+4}\phi_{2k+3}$ and Its Applications (`arXiv:2502.01875v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications* (`arXiv:2502.01875v1`, `main.tex`), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All declarations lie inside `namespace Papers.arxiv_2502_01875` and are built directly on canonical shared carriers (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `Nat.Partition`, `Nat.Partition.overpartitions`, `Nat.Partition.distinctBipartitions`, `Nat.Partition.overpartitionSeries`, `Nat.Partition.distinctBipartitionSeries`, and `QCalculus` hypergeometric/theta summation lemmas).

## Source & Attribution

- **Title**: *On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2025 George E. Andrews, Mohamed El Bachraoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01875 (`arXiv:2502.01875v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, corollary, concrete $n = 5$ enumeration, and concluding dual double-series relation in `main.tex` (`arXiv:2502.01875v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General multivariable identity & specializations (`main.tex:107--156`, Section 1 & Section 8)**: rational prefactors $C(z, y)$ and $D(z, y)$, primitive cube-root-of-unity $q$-Pochhammer splitting, the telescoping $k = 2$ tail lemma, the inductive cleared-pole and general $k = n + 1$ multivariable identity (Theorem 1), and the $k = 2, 3$ corollaries (Corollary 1(a)--(b)).
- **Overpartitions, overpartition pairs & restricted subclass $A(n)$ (`main.tex:162--258`, Section 1)**: analytic and formal generating functions for $\overline{p}(n)$, $\overline{p}_d(n)$, $\overline{pp}(n)$, and $\overline{pp}_d(n)$ (Definitions 1--2); combinatorial definition of $A(n)$, $A_0(n), A_1(n), A'(n)$, $A_2(n), A_3(n), A''(n)$ (Definition 3), generating functions (1.1) and (1.2), infinite-product evaluations via Theorem 2, and the concrete $n = 5$ counts ($A(5) = 14$, $A_0(5) = A_1(5) = 7$, $A'(5) = 0$, $A_2(5) = A_3(5) = 7$, $A''(5) = 0$).
- **Single-sum identities (`main.tex:269--312`, Sections 2--4)**: all 8 univariate identities of Theorem 2 ((2.1)--(2.4)) and Theorem 3(a)--(d) for $\lVert q \rVert < 1$.
- **Double-sum identities (`main.tex:314--410`, Sections 2, 5, 6)**: all intermediate identities (5.1)--(5.2) and (6.1)--(6.4), and all 12 double-sum identities of Theorems 4, 5, and 6 (`HasSum`, `tsum`, and iterated `∑' m, ∑' n` forms) for $\lVert q \rVert < 1$.
- **Base-$q^2$ single and double sums (`main.tex:417--464`, Sections 2 & 7)**: all 4 univariate identities of Theorem 7 ($\lVert q \rVert < 1$) and all 4 double-sum identities of Theorem 8 ($\lVert q \rVert < 1$, $q \ne 0$).
- **Concluding dual double-series relation (`main.tex:891--942`, Section 9)**: $F(y, z)$, $K(x, y, z)$, $L(x, y, z)$, and (9.1).
- **Repaired source discrepancies**: seven misprints in printed statements or concrete listings of `arXiv:2502.01875v1` (`main.tex` lines 186, 237, 275, 303, 445, 450, and 460) are formally refuted by standard-Lean-axioms counterexamples in `Errata.lean` and `RestrictedPairA.lean`, with every repaired identity proved in full; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source lines (`main.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_01875.lean` | Root module re-exporting all paper modules | Full paper |
| `Papers/arxiv_2502_01875/CubeRootSplitting.lean` | `qC`, `qD`, `omega3`, cubic $q$-Pochhammer splitting | 107--111, 256--258 |
| `Papers/arxiv_2502_01875/TelescopingTail.lean` | `coeffA`, Lagrange form, `generalSumTerm`, $k = 2$ tail | 116--137, 146--148 |
| `Papers/arxiv_2502_01875/GeneralTheorem.lean` | Absolute summability, cleared-pole & general Theorem 1 | 116--137, 731--890 |
| `Papers/arxiv_2502_01875/GeneralIdentity.lean` | Corollary 1(a)--(b) ($k = 2, 3$), joint witness | 142--156 |
| `Papers/arxiv_2502_01875/SingleSums.lean` | Single sums: Theorems 2 and 3 (repaired) | 269--312, 466--589 |
| `Papers/arxiv_2502_01875/DoubleSumsOne.lean` | (5.1)--(5.2), (6.1)--(6.4), Theorems 4 and 5 | 328--382, 590--686 |
| `Papers/arxiv_2502_01875/DoubleSumsTwo.lean` | Double sums: Theorem 6(a)--(d) | 384--410, 689--692 |
| `Papers/arxiv_2502_01875/BaseQ2Identities.lean` | Base-$q^2$ sums: Theorems 7 and 8 (repaired), witness | 417--464, 696--729 |
| `Papers/arxiv_2502_01875/ConcludingIdentity.lean` | `seriesF`, `seriesK`, `seriesL`, (9.1), witness | 891--942 |
| `Papers/arxiv_2502_01875/AnalyticPartitionSeries.lean` | Analytic GFs ($\lVert q \rVert < 1$) for $\mathcal{D}_{\ge r}(n)$, distinct & unrestricted partitions | 162--226 (analytic bridge) |
| `Papers/arxiv_2502_01875/OverpartitionPairs.lean` | Definitions 1--2 ($\overline{p}, \overline{p}_d, \overline{pp}, \overline{pp}_d$) & repaired $\overline{pp}_d$ GF | 162--188 |
| `Papers/arxiv_2502_01875/RestrictedPairA.lean` | Definition 3 (`IsPairA`, $A, A_0..A_3, A', A''$), finite decomposition, $n = 5$ counts & line-237 witness | 198--220, 228--252 |
| `Papers/arxiv_2502_01875/RestrictedPairASeries.lean` | Analytic GFs (1.1), (1.2) and infinite-product evaluations | 207--226, 254--255 |
| `Papers/arxiv_2502_01875/Errata.lean` | Standard-Lean-axioms counterexamples at $q = 1/2$ for printed statement discrepancies | 186, 275, 303, 445, 450, 460 |
| [Formalization Notes](#formalization-notes) | Catalog of compiled source statement discrepancies and repairs | — |

## Verification

Verified on a frozen commit using scoped Lean 4 checks (`lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2502_01875`, and `lake exe axioms --module Papers.arxiv_2502_01875`), confirming zero `sorry`s and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records statement discrepancies in the compiled source `main.tex` (`arXiv:2502.01875v1`, George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*) under its standing domain assumptions ($\lVert q \rVert < 1$, and $q \ne 0$ for expressions containing $q^{-1}$). Each item below is accompanied by a public, compiling counterexample theorem in Lean 4 proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the repaired theorem.

### 1. Definition 2, overpartition pairs into distinct parts (`main.tex:186`, `arXiv:2502.01875v1`)

- **Printed statement**:
  $$\sum_{n=0}^\infty \overline{pp}_d(n)\, q^n = \frac{(-q; q)_\infty^2}{(-q; q)_\infty^2} = (-q; q)_\infty^4.$$
- **Discrepancy**: The intermediate quotient has $(-q; q)_\infty^2$ in the denominator instead of $1$ (a sign/copying misprint from line 181 where the denominator is $(q; q)_\infty^2$). Whenever $(-q; q)_\infty \ne 0$, the printed quotient simplifies to $1$, whereas $(-q; q)_\infty^4 \ne 1$ for generic $\lVert q \rVert < 1$.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.def2_line_186_counterexample` in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_distinctOverpartitionPairCount`, `Papers.arxiv_2502_01875.tsum_distinctOverpartitionPairCount`, and `Papers.arxiv_2502_01875.distinctOverpartitionPairSeries_eq_tprod` in `Papers/arxiv_2502_01875/OverpartitionPairs.lean`, proving the generating function $(-q; q)_\infty^4$.

### 2. Definition 3, $n = 5$ enumeration for $A(5)$ (`main.tex:237`, `arXiv:2502.01875v1`)

- **Printed statement**: Lists $\big((\bar{2}, \bar{1}), (2)\big)$ as the 14th overpartition pair counted by $A(5) = 14$.
- **Discrepancy**: In $\big((\bar{2}, \bar{1}), (2)\big)$, the second component contains the non-overlined part $2$, which is not divisible by $3$ and therefore violates Definition 3 (`main.tex:201`: "its non-overlined parts are all $\equiv 0 \bmod 3$ and $< 3s(\lambda_1)$"). The pair $\big((\bar{2}, \bar{1}), (\bar{2})\big)$ already appears as the 13th entry on `main.tex:236` and in $A_0(5)$ on `main.tex:243`; the intended 14th pair (contributing to $A_1(5) = 7$ and $A_3(5) = 7$) is $\big((2, \bar{1}), (\bar{2})\big)$.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.not_isPairA_def3_line_237_misprint_witness` (paired with `Papers.arxiv_2502_01875.isDistinctOverpartitionPair_def3_line_237_misprint_witness`) in `Papers/arxiv_2502_01875/RestrictedPairA.lean`.
- **Repaired formalization**: `Papers.arxiv_2502_01875.countA_five` ($A(5) = 14$), `Papers.arxiv_2502_01875.countA0_five` ($A_0(5) = 7$), `Papers.arxiv_2502_01875.countA1_five` ($A_1(5) = 7$), `Papers.arxiv_2502_01875.countA'_five` ($A'(5) = 0$), `Papers.arxiv_2502_01875.countA2_five` ($A_2(5) = 7$), `Papers.arxiv_2502_01875.countA3_five` ($A_3(5) = 7$), `Papers.arxiv_2502_01875.countA''_five` ($A''(5) = 0$), and `Papers.arxiv_2502_01875.isPairA_witness_five` for $\big((2, \bar{1}), (\bar{2})\big)$ in `Papers/arxiv_2502_01875/RestrictedPairA.lean`.

### 3. Theorem 2, equation (2.1) (`main.tex:274--275`, `arXiv:2502.01875v1`)

- **Printed statement**:
  $$\sum_{n \ge 1} q^n (q^n; q)_\infty (-q^{n+1}; q)_\infty^2 (q^3; q^3)_{n-1} = \frac{(q^2; q^2)}{(q; q^2)_\infty} - (q^3; q^3)_\infty.$$
- **Discrepancy**: The numerator $(q^2; q^2)$ omits the subscript $\infty$; in standard $q$-series notation `(q^2; q^2)` equals `(q^2; q^2)_1 = 1 - q^2`, whereas the proof at `main.tex:492` gives $(q, -q, -q; q)_\infty - (q^3; q^3)_\infty = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty} - (q^3; q^3)_\infty$.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.thmA'_1_a_missing_inf_counterexample` in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_thmA'_1_a` and `Papers.arxiv_2502_01875.tsum_thmA'_1_a` in `Papers/arxiv_2502_01875/SingleSums.lean`, together with `Papers.arxiv_2502_01875.hasSum_countA'_eq_prod` and `Papers.arxiv_2502_01875.tsum_countA'_eq_prod` in `Papers/arxiv_2502_01875/RestrictedPairASeries.lean`.

### 4. Theorem 3(b) (`main.tex:301--303`, `arXiv:2502.01875v1`)

- **Printed statement**:
  $$\sum_{n \ge 1} \frac{q^n}{(-q^{n+1}; q)_\infty (-q^n; q)_\infty^2 (-q^3; q^3)_n} = \frac{1}{3} \left( \frac{1}{(-q^3; q^3)_\infty} - \frac{1}{(-q; q)_\infty} \right).$$
- **Discrepancy**: The second term omits the exponent $3$ on $(-q; q)_\infty$; the true right-hand side is $\frac{1}{3} \left( \frac{1}{(-q^3; q^3)_\infty} - \frac{1}{(-q; q)_\infty^3} \right)$.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.thmA'_2_b_counterexample` in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_thmA'_2_b` and `Papers.arxiv_2502_01875.tsum_thmA'_2_b` in `Papers/arxiv_2502_01875/SingleSums.lean`.

### 5. Theorem 8(a) (`main.tex:442--446`, `arXiv:2502.01875v1`)

- **Printed statement**: Prints the middle right-hand term as
  $$+ \frac{q(q^6; q^6)_\infty}{(1 + q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2}.$$
- **Discrepancy**: Both the leading sign and the factor $1 + q^3$ are misprinted; the true middle term is
  $$- \frac{q(q^6; q^6)_\infty}{(1 - q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2}.$$
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.thmDS_4_a_counterexample` in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_baseQ2_double_a`, `Papers.arxiv_2502_01875.tsum_baseQ2_double_a`, and `Papers.arxiv_2502_01875.tsum_tsum_baseQ2_double_a` in `Papers/arxiv_2502_01875/BaseQ2Identities.lean`.

### 6. Theorem 8(b) (`main.tex:447--451`, `arXiv:2502.01875v1`)

- **Printed statement**: Prints the first right-hand term as
  $$\frac{(-q^6; q^6)_\infty}{(-q^2; q^2)_\infty (q^4; q^4)_\infty}.$$
- **Discrepancy**: The denominator factor $(-q^2; q^2)_\infty$ has an extraneous minus sign; the true first term is
  $$\frac{(-q^6; q^6)_\infty}{(q^2; q^2)_\infty (q^4; q^4)_\infty}.$$
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2502_01875.thmDS_4_b_counterexample` in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_baseQ2_double_b`, `Papers.arxiv_2502_01875.tsum_baseQ2_double_b`, and `Papers.arxiv_2502_01875.tsum_tsum_baseQ2_double_b` in `Papers/arxiv_2502_01875/BaseQ2Identities.lean`.

### 7. Theorem 8(d) (`main.tex:457--461`, `arXiv:2502.01875v1`)

- **Printed statement**:
  $$\frac{1}{3}\frac{(q^6; q^6)_\infty}{(q^2; q^2)_\infty^3} + \frac{1}{3}{q(q; q)_\infty (q^{-1}; q^2)_\infty}{(1 + q + q^2)(q^6; q^6)_\infty} - \frac{q}{1 + q + q^2}.$$
- **Discrepancy**: Two misprints occur in `main.tex:460`: (i) `\fr` is omitted before `{q(q; q)_\infty (q^{-1}; q^2)_\infty}{(1 + q + q^2)(q^6; q^6)_\infty}`, causing the second term in the compiled output to render as a product rather than a fraction; and (ii) even after restoring `\fr`, the first term prints $\frac{1}{3}\frac{(q^6; q^6)_\infty}{(q^2; q^2)_\infty^3}$ instead of $\frac{1}{3}\frac{(q, q^3; q^2)_\infty}{(q^2; q^2)_\infty^2}$.
- **Lean counterexamples (standard Lean axioms)**: `Papers.arxiv_2502_01875.thmDS_4_d_literal_product_counterexample` (literal compiled product form) and `Papers.arxiv_2502_01875.thmDS_4_d_counterexample` (with `\fr` restored in the second term) in `Papers/arxiv_2502_01875/Errata.lean` at $q = 1/2$.
- **Repaired formalization**: `Papers.arxiv_2502_01875.hasSum_baseQ2_double_d`, `Papers.arxiv_2502_01875.tsum_baseQ2_double_d`, and `Papers.arxiv_2502_01875.tsum_tsum_baseQ2_double_d` in `Papers/arxiv_2502_01875/BaseQ2Identities.lean`.
