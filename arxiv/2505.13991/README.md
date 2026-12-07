# Formalization of "The $abc$ conjecture is true almost always" (`arXiv:2505.13991`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes comparing the Lean 4 statements against the compiled LaTeX source
`main.tex` (`arXiv:2505.13991`, submitted May 20, 2025).

### 1. Coprime Triple Count Asymptotic Constant (Section 1, line 127)

- **Source location**: `main.tex` (`arXiv:2505.13991`), Section 1, line 127:
  > *"If we count solutions to $a+b=c$ in a cube $(a,b,c)\in\{1,\ldots,N\}^3$, there are $O(N^2)$ many such triples. In fact there are about $\frac{6}{\pi^2} N^2$ such coprime triples."*
- **Note**: For triples $(a, b, c) \in \{1, \ldots, N\}^3$ satisfying $a + b = c$, the pair $(a, b)$ must lie in the triangle $a \ge 1$, $b \ge 1$, $a + b \le N$, which contains only $N(N - 1)/2 < \frac{1}{2} N^2$ integer pairs in total (even before imposing $\gcd(a, b) = 1$). Because $\frac{6}{\pi^2} \approx 0.6079 > \frac{1}{2}$ (indeed $\frac{6}{\pi^2} - \frac{1}{2} > \frac{1}{10}$), the asymptotic count of coprime solutions to $a + b = c$ in $\{1, \ldots, N\}^3$ is $\sim \frac{3}{\pi^2} N^2$, rather than $\frac{6}{\pi^2} N^2$ (the factor $\frac{6}{\pi^2}$ is the density of coprime pairs in the full square $\{1, \ldots, N\}^2$, not in the half-square $a + b \le N$).
- **Lean witness**: `Papers.arxiv_2505_13991.errata_line127_coprime_triples_upper_bound` proves under standard Lean axioms that for all $N \in \mathbb{N}$ the count of coprime triples $(a, b, c) \in \{1, \ldots, N\}^3$ with $a + b = c$ is at most $N(N - 1)/2$, is strictly below $\frac{1}{2} N^2$ for all $N \ge 1$, and that $\frac{1}{10} < \frac{6}{\pi^2} - \frac{1}{2}$.

### 2. Pairwise Radical Exponent in the Proof of Theorem 1.1 (Section 3, lines 261, 266, 271, 273)

- **Source location**: `main.tex` (`arXiv:2505.13991`), Section 3, lines 261, 266, 271, and 273:
  > *"Thus there is some choice of $xy \in \{ab, ac, bc\}$ that satisfies $\mathrm{rad}(xy) \le c^{\frac{2}{3} - \varepsilon}$."*
- **Note**: From $\mathrm{rad}(ab)\mathrm{rad}(ac)\mathrm{rad}(bc) = \mathrm{rad}(abc)^2 < c^{2 - 2\varepsilon}$, taking the minimum of the three factors yields
  \[
    \min\bigl(\mathrm{rad}(ab),\, \mathrm{rad}(ac),\, \mathrm{rad}(bc)\bigr) < c^{\frac{2 - 2\varepsilon}{3}} = c^{\frac{2}{3} - \frac{2}{3}\varepsilon},
  \]
  whose exponent is $\frac{2}{3} - \frac{2}{3}\varepsilon$ rather than $\frac{2}{3} - \varepsilon$ when $\varepsilon > 0$. For instance, for $(a, b, c) = (3, 125, 128)$ and $\varepsilon = \frac{14}{47} > 0$, we have $\gcd(3, 125) = 1$, $3 + 125 = 128$, and $\mathrm{rad}(3 \cdot 125 \cdot 128) = 30 < 128^{33/47} = 128^{1 - 14/47}$ (since $30^{47} < 128^{33}$), so $(3, 125, 128) \in \mathcal{E}_{14/47}(128)$, yet
  \[
    \min\bigl(\mathrm{rad}(3 \cdot 125),\, \mathrm{rad}(3 \cdot 128),\, \mathrm{rad}(125 \cdot 128)\bigr) = \min(15, 6, 10) = 6 > 128^{\frac{2}{3} - \frac{14}{47}} = 128^{52/141}
  \]
  (since $128^{52} < 6^{141}$). Consequently, the intermediate sum ranges and final sharp exponent in Section 3 are $r \le N^{2/3 - 2\varepsilon/3}$ and $|\mathcal{E}_\varepsilon(N)| \le N^{2/3 - 2\varepsilon/3 + o(1)}$, which still implies the headline Theorem 1.1 bound $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(N^{2/3})$.
- **Lean witness and amended statement**: `Papers.arxiv_2505_13991.errata_line261_counterexample` proves under standard Lean axioms that $(3, 125, 128) \in \mathcal{E}_{14/47}(128)$ while all three pairwise radicals exceed $128^{2/3 - 14/47}$; `Papers.arxiv_2505_13991.thm_deBr_sharp` proves the corrected bound $|\mathcal{E}_\varepsilon(N)| \le C_{\varepsilon,\delta} N^{2/3 - 2\varepsilon/3 + \delta}$ for all $\varepsilon, \delta > 0$, and `Papers.arxiv_2505_13991.thm_deBr` deduces Theorem 1.1 ($|\mathcal{E}_\varepsilon(N)| \le C_\varepsilon N^{2/3}$).

## Source & Attribution

- **Title**: *The $abc$ conjecture is true almost always*
- **Author(s)**: Jared Duker Lichtman
- **Copyright**: Copyright © 2025 Jared Duker Lichtman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13991 (`arXiv:2505.13991v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Proved unconditionally under standard Lean axioms**:
  - The exceptional set $\mathcal{E}_\varepsilon(N)$ (`Nat.abcExceptionalSet`) and the equivalences
    between `TauCeti.AbcConjecture`, the strict lower bound $\mathrm{rad}(abc) > K_\varepsilon c^{1-\varepsilon}$,
    finiteness of exceptional solutions, and $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(1)$
    (`intro_abc_equiv`).
  - Section 2 divisor bound $\tau(n) \le O_\varepsilon(n^\varepsilon)$ and $\tau(n) \le n^{o(1)}$
    (`lem_div_rpow`, `lem_div`), explicit Euler-product and uniform fixed-radical counting bounds
    $|\mathcal{R}(r, N)| \le O_\varepsilon(N^\varepsilon)$ and $|\mathcal{R}(r, N)| \le N^{o(1)}$
    (`card_fixedRadicalIcc_le`, `lem_radical_rpow`, `lem_radical`), two-sided bounded-radical
    estimate $|\mathcal{B}(\lambda, N)| = N^{\lambda + o(1)}$ for $0 \le \lambda \le 1$
    (`cor_rad_rpow`, `cor_rad_lower`, `cor_rad`), and the $O(1/\log\log)$ optimizations
    (`remark_divisor_loglog`, `remark_radical_loglog`).
  - Section 3 elementary proof of Theorem 1.1 (`thm_deBr_sharp`, `thm_deBr`, `thm_deBr_isBigO`),
    including the sharp exponent bound $|\mathcal{E}_\varepsilon(N)| \le C_{\varepsilon,\delta}
    N^{2/3 - 2\varepsilon/3 + \delta}$ for all $\varepsilon, \delta > 0$.
  - Concrete non-vacuity witness $(1, 8, 9) \in \mathcal{E}_{1/10}(9)$ and compiling counterexamples
    for the two arithmetic slips documented in `## Formalization Notes`.
- **Conditional scope (explicit `Prop` hypothesis under standard Lean axioms)**:
  - Theorem 1.2 (`thm_power`, `thm_power_isBigO`, `thm_power_isLittleO_two_thirds`), which in the
    paper cites the 2024 preprint of Browning, Lichtman, and Teräväinen (`arXiv:2410.12234`,
    Theorem 1.2: $|\mathcal{E}_\varepsilon(N)| \le O_\varepsilon(N^{33/50})$) without proving it,
    is stated conditionally under the explicit named `Prop` hypothesis
    `Nat.BrowningLichtmanTeravainenHypothesis` (defined in
    `PaperLib.NumberTheory.Diophantine.AbcExceptional`).

## Section-to-Module Mapping

| Source Section | Source Labels / Statements | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | `\label{eq:abc}`, line 137 | `Papers/arxiv_2505_13991/DeBruijnAbc.lean` | `intro_abc_equiv`, `one_eight_nine_mem_exceptionalSet` |
| Section 1 (Main Theorems) | Theorem 1.1, Theorem 1.2 (`\label{thm:power}`, conditional) | `Papers/arxiv_2505_13991/DeBruijnAbc.lean` | `thm_deBr_sharp`, `thm_deBr`, `thm_deBr_isBigO`, `thm_power`, `thm_power_isBigO`, `thm_power_isLittleO_two_thirds` |
| Section 2 (Divisor & Fixed Radical) | Lemma 2.1, Lemma 2.2, Remark 2.4 | `Papers/arxiv_2505_13991/DivisorRadical.lean` | `lem_div_rpow`, `lem_div`, `radicalRpowBoundConst`, `card_fixedRadicalIcc_le`, `lem_radical_rpow`, `lem_radical`, `remark_divisor_loglog`, `remark_radical_loglog` |
| Section 2 (Bounded Radical) | Corollary 2.3 | `Papers/arxiv_2505_13991/BoundedRadical.lean` | `cor_rad_rpow`, `cor_rad_lower`, `cor_rad` |
| Section 3 (Proof of Thm. 1.1) | Sharp de Bruijn bound & Section 1/3 formalization notes witnesses | `Papers/arxiv_2505_13991/DeBruijnAbc.lean` | `thm_deBr_sharp`, `errata_line127_coprime_triples_upper_bound`, `errata_line261_counterexample` |
| Umbrella Re-export | Full paper export | `Papers/arxiv_2505_13991.lean` | Re-exports `DivisorRadical`, `BoundedRadical`, and `DeBruijnAbc` |
