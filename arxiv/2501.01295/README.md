# On a Conjecture Concerning the Complementary Second Zagreb Index

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Hicham Saber, Tariq Alraqad, Akbar Ali, Abdulaziz M. Alanazi, and Zahid Raza, *On a Conjecture Concerning the Complementary Second Zagreb Index*, `arXiv:2501.01295v1` (2025-01-02).

All mathematical definitions, conjecture and problem predicates, propositions, lemmas, corollaries, finite-order boundary characterizations, and Table 1 optimal clique-order values from the compiled LaTeX source (`29Dec24_cM2_Conj.tex`, `arXiv:2501.01295v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero unproved hypotheses in any proved theorem of the paper.

## Conditional Hypotheses

- **Furtula–Oz Conjecture (Conjecture 1, `29Dec24_cM2_Conj.tex:175–177`)**: formalized as the explicit `Prop` predicates `Papers.arxiv_2501_01295.FurtulaOzConjectureFor` and `Papers.arxiv_2501_01295.FurtulaOzConjecture` (citing Furtula and Oz, *MATCH Commun. Math. Comput. Chem.* 93 (2025), 247–263). Matching Problem 1 (`29Dec24_cM2_Conj.tex:192–196`, *"Assuming that Conjecture 1 is true, determine $k$ as a function of $n$"*), `(hconj : FurtulaOzConjectureFor n)` is passed as an explicit hypothesis in `Papers.arxiv_2501_01295.isConnectedCM2Maximizer_splitCliqueIndepJoin_iff` and `Papers.arxiv_2501_01295.exists_maximizer_iso_splitCliqueIndepJoin_iff`. All main results proved in `arXiv:2501.01295v1` (Propositions 2–5, Corollary 1, Table 1, Lemma 6, and Proposition 7) are completely unconditional.

## Formalization Notes

The notes below record one finite-order boundary discrepancy observed during the Lean 4 formalization of:

> Hicham Saber, Tariq Alraqad, Akbar Ali, Abdulaziz M. Alanazi, and Zahid Raza, *On a Conjecture Concerning the Complementary Second Zagreb Index*, `arXiv:2501.01295v1` (2025-01-02).

---

### 1. Finite-Order Boundary Exceptions in Corollary 2

- **Source location**: `29Dec24_cM2_Conj.tex` (`arXiv:2501.01295v1`), Section 2, lines 331–335, Corollary 2.
- **Original statement**:
  > If $G$ is a graph having the maximum value of $cM_2$ over the class $\{K_k + \overline{K}_{n - k} : 1 \le k \le n - 2, \, n \ge 11\}$, then $\frac{3}{10} n < k < \frac{4}{10} n$.
- **Mathematical observation**:
  For fixed real $y \ge 11$, Proposition 5 establishes that the real polynomial $f(x, y) = x (y - x)((y - 1)^2 - x^2)$ attains its continuous maximum over $[1, y - 2]$ inside the open interval $(\frac{372}{1000} y, \frac{392}{1000} y) \subset (\frac{3}{10} y, \frac{4}{10} y)$. When restricting to integer clique orders $k \in \{1, \dots, n - 2\}$, the nearest integer maximizer to the continuous peak $x_0(n) \in (\frac{373}{1000} n, \frac{391}{1000} n)$ can reach or cross $\frac{4}{10} n$ for five small orders $n \in \{12, 15, 20, 25, 30\}$ before the asymptotic gap $(\frac{4}{10} - \frac{391}{1000}) n$ dominates:
  1. At $n = 12$, the values $k = 4$ and $k = 5$ tie for the maximum $cM_2(K_4 + \overline{K}_8) = cM_2(K_5 + \overline{K}_7) = 3360$ over $1 \le k \le 10$, while $5 > \frac{4}{10} \cdot 12 = 4.8$ (Table 1 records the smaller tied maximizer $k = 4$).
  2. At $n \in \{15, 20, 25, 30\}$ ($n = 5m$ with $m \in \{3, 4, 5, 6\}$), $f(2m, 5m) - f(2m - 1, 5m) = -3m(m^2 - 7m + 2) > 0$, so the unique integer maximizers over $1 \le k \le n - 2$ are $k = \frac{2}{5} n \in \{6, 8, 10, 12\}$ (matching the values reported in Table 1, lines 361, 366, 371, and 376 of `29Dec24_cM2_Conj.tex`), where $k = \frac{4}{10} n$ holds with equality rather than strict inequality. For all $m \ge 7$ ($n \ge 35$), $m^2 - 7m + 2 \ge 2 > 0$, so $f(2m, 5m) < f(2m - 1, 5m)$.
- **Formalized counterexamples (in `Papers/arxiv_2501_01295/Bidegreed.lean`)**:
  - `Papers.arxiv_2501_01295.corollary2_counterexample_n12`: proves on `splitCliqueIndepJoin 12 5` that `k = 5` maximizes $cM_2(K_j + \overline{K}_{12 - j})$ over $1 \le j \le 10$ while $\frac{4}{10} \cdot 12 < 5$.
  - `Papers.arxiv_2501_01295.corollary2_counterexample_n15` and `Papers.arxiv_2501_01295.corollary2_counterexample_multiples_of_five`: prove on `splitCliqueIndepJoin n (2 * n / 5)` for $n \in \{15, 20, 25, 30\}$ that $k = 2n / 5$ uniquely maximizes $cM_2(K_j + \overline{K}_{n - j})$ over $1 \le j \le n - 2$ and satisfies $k = \frac{4}{10} n$, and `Papers.arxiv_2501_01295.not_corollary2_literal` directly refutes the literal universal statement for all $n \ge 11$.
- **Sharp amended statements (in `Papers/arxiv_2501_01295/Bidegreed.lean` and `Papers/arxiv_2501_01295/Tridegreed.lean`)**:
  - `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_lower_bound`: the strict lower bound $\frac{3}{10} n < k$ holds unconditionally for every $n \ge 11$ and every maximizer $k \in [1, n - 2]$.
  - `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_bounds_of_ne` and `Papers.arxiv_2501_01295.forall_optimal_splitCliqueIndepJoin_strict_bounds_iff`: for $n \ge 11$, every maximizer $k \in [1, n - 2]$ satisfies the strict two-sided bound $\frac{3}{10} n < k < \frac{4}{10} n$ if and only if $n \notin \{12, 15, 20, 25, 30\}$; in particular, `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le` establishes $\frac{3}{10} n < k < \frac{4}{10} n$ for all $n \ge 31$.
  - `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_weak_bounds` and `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_unconditional_bounds`: prove $\frac{3}{10} n < k \le \frac{4}{10} n$ for all $n \ge 11$ with $n \ne 12$, and $\frac{3}{10} n < k \le \frac{5}{12} n$ unconditionally for all $n \ge 11$.
  - Downstream impact on Proposition 7: Proposition 7 itself holds unconditionally as stated in `arXiv:2501.01295v1` for all $n \ge 11$ (including $n \in \{12, 15, 20, 25, 30\}$), because at $n \in \{15, 20, 25, 30\}$ every connected tridegreed graph $G$ of maximum degree $n - 1$ satisfies $cM_2(G) < cM_2(K_{2n/5 - 1} + \overline{K}_{3n/5 + 1})$ with $t = \frac{2}{5} n - 1 \in (\frac{3}{10} n, \frac{4}{10} n)$ (`Papers.arxiv_2501_01295.complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple` and `Papers.arxiv_2501_01295.tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin`).

## Source & Attribution

- **Title**: *On a Conjecture Concerning the Complementary Second Zagreb Index*
- **Author(s)**: Hicham Saber, Tariq Alraqad, Akbar Ali, Abdulaziz M. Alanazi, Zahid Raza
- **Copyright**: Copyright © 2025 Hicham Saber, Tariq Alraqad, Akbar Ali, Abdulaziz M. Alanazi, Zahid Raza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01295 (`arXiv:2501.01295v1`, 2025-01-02); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_01295/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the `arXiv:2501.01295v1` preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

For a finite simple graph $G = (V, E)$, the **complementary second Zagreb index** (CSZ index) is defined by

$$cM_2(G) = \sum_{uv \in E(G)} \lvert d_u(G)^2 - d_v(G)^2 \rvert,$$

where $d_u(G)$ is the degree of vertex $u$ in $G$. Furtula and Oz (*MATCH Commun. Math. Comput. Chem.* 93 (2025), 247–263) conjectured that every graph $G^*$ maximizing $cM_2$ among connected $n$-order graphs ($n \ge 5$) is isomorphic to the split join $K_k + \overline{K}_{n - k}$ for some $k < \lceil n / 2 \rceil$ (Conjecture 1), and posed the problem of determining the optimal clique order $k$ as a function of $n$ (Problem 1).

All declarations in this formalization reside inside `namespace Papers.arxiv_2501_01295` and are proved under standard Lean axioms:

1. **Core invariant, split joins, conjecture predicates, and degree-fiber decomposition** (`Defs.lean`): defines `complementarySecondZagrebIndex` ($cM_2(G)$ via `SimpleGraph.edgeDegreeSum`) and its natural-valued counterpart `complementarySecondZagrebIndexNat`; constructs $K_k + \overline{K}_{n - k}$ (`splitCliqueIndepJoin`, Figure 1) via `SimpleGraph.join` and evaluates its vertex degrees, degree finset, and closed-form index $k(n - k)((n - 1)^2 - k^2)$; defines the maximum-degree vertex finset $M(G)$ (`maxDegreeVerts`) and connected order-$n$ maximizers (`IsConnectedCM2Maximizer`, proving existence for all $n \ge 1$); states Furtula and Oz's Conjecture 1 (`FurtulaOzConjectureFor`, `FurtulaOzConjecture`) and Problem 1 optimality predicate (`IsFurtulaOzOptimalCliqueOrder`) as `Prop` definitions; and establishes the $\ell$-degreed predicates (`HasNumDegrees`, `IsBidegreed`, `IsTridegreed`) together with the ordered degree-fiber expansion of Eq. (6).
2. **General extremal properties of connected $cM_2$-maximizers** (`GeneralExtremal.lean`): proves the single-edge addition formula (Eq. (1)) and Proposition 2 ($\Delta(G^*) = n - 1$ for $n \ge 4$), Proposition 3 (no two minimum-degree vertices of $G^*$ are adjacent), Eq. (2) and Proposition 4 ($\lvert M(G^*) \rvert \le -\frac{2}{3} n + \frac{3}{2} + \frac{1}{6}\sqrt{52 n^2 - 132 n + 81}$), Corollary 1 ($\lvert M(G^*) \rvert < \frac{5352}{10000} n$), and an explicit order-$4$ non-vacuity witness on $K_1 + \overline{K}_3$.
3. **Connected bidegreed graphs, Corollary 2 boundary analysis, and Table 1** (`Bidegreed.lean`): proves Proposition 5 (sharp upper bound $cM_2(G) \le k(n - k)((n - 1)^2 - k^2)$ with equality if and only if $G \cong K_k + \overline{K}_{n - k}$, together with the continuous peak bound in $(\frac{372}{1000}, \frac{392}{1000})$ for $n \ge 11$); analyzes Corollary 2, proving both the finite-order boundary counterexamples at $n = 12$ ($k = 5$, tied with $k = 4$) and $n \in \{15, 20, 25, 30\}$ ($k = \frac{2}{5} n = \frac{4}{10} n$) and the sharp necessary and sufficient condition $n \notin \{12, 15, 20, 25, 30\}$ (in particular all $n \ge 31$) for $\frac{3}{10} n < k < \frac{4}{10} n$ (see `## Formalization Notes`); and verifies all $145$ optimal clique-order entries of Table 1 ($5 \le n \le 149$), including uniqueness except at the two exact ties $n = 12$ ($k \in \{4, 5\}$) and $n = 117$ ($k \in \{45, 46\}$). (The external bibliographical remark in the paper noting that the sequence of Table 1 was absent from the OEIS online database is non-mathematical metadata outside deductive scope.)
4. **Connected tridegreed graphs of maximum degree $n - 1$** (`Tridegreed.lean`): proves Lemma 6, the tridegreed degree-fiber expansion (Eq. (7)), and Proposition 7 unconditionally for all $n \ge 11$ (including the four boundary orders $n \in \{15, 20, 25, 30\}$ via an exact algebraic deficit analysis), showing that every connected tridegreed $n$-order graph $G$ with maximum degree $n - 1$ satisfies $cM_2(G) < cM_2(K_t + \overline{K}_{n - t})$ for some integer $t$ with $\frac{3}{10} n < t < \frac{4}{10} n$, together with concrete tridegreed witnesses on `Fin 11` and `Fin 15`.

## Section-to-Module Mapping

| Paper section (`arXiv:2501.01295v1`) | Source items | Lean module | Key declarations (`Papers.arxiv_2501_01295`) |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | $cM_2(G)$, join $K_k + \overline{K}_{n - k}$ (Figure 1), Conjecture 1, Problem 1 | `Papers/arxiv_2501_01295/Defs.lean` | `complementarySecondZagrebIndex`, `splitCliqueIndepJoin`, `FurtulaOzConjectureFor`, `FurtulaOzConjecture`, `IsFurtulaOzOptimalCliqueOrder` |
| Section 2 (Results) | Proposition 2 (Eq. (1)), Proposition 3, Proposition 4 (Eq. (2)), Corollary 1 | `Papers/arxiv_2501_01295/GeneralExtremal.lean` | `maxDegree_eq_card_sub_one_of_isConnectedCM2Maximizer`, `not_adj_of_degree_eq_minDegree_of_isConnectedCM2Maximizer`, `card_maxDegreeVerts_le_of_isConnectedCM2Maximizer`, `card_maxDegreeVerts_lt_mul_of_isConnectedCM2Maximizer` |
| Section 2 (Results) | $\ell$-degreed graphs, Proposition 5 (Eqs. (3)–(4)), Corollary 2, Table 1 | `Papers/arxiv_2501_01295/Defs.lean`, `Papers/arxiv_2501_01295/Bidegreed.lean` | `HasNumDegrees`, `IsBidegreed`, `bidegreed_maxDegree_cm2_bounds_and_eq_iff`, `forall_optimal_splitCliqueIndepJoin_strict_bounds_iff`, `optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le`, `isFurtulaOzOptimalCliqueOrder_table1` |
| Section 2 (Results) | Lemma 6, Eq. (6), Proposition 7 (Eq. (7)) | `Papers/arxiv_2501_01295/Defs.lean`, `Papers/arxiv_2501_01295/Tridegreed.lean` | `weighted_sq_diff_triple_le`, `complementarySecondZagrebIndex_eq_sum_range_interFiberEdgeCount`, `complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple`, `tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin` |

## Verification

From the repository root, build and verify all leaf modules and their axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2501_01295.Defs Papers.arxiv_2501_01295.GeneralExtremal Papers.arxiv_2501_01295.Bidegreed Papers.arxiv_2501_01295.Tridegreed
lake exe axioms --root Papers
```
