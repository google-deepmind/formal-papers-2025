# A Note on Exact State Visit Probabilities in Two-State Markov Chains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Mohammad Taha Shah
- **Source**: `arXiv:2502.03073v2` (`ArticleTemplate.tex`)
- **Umbrella module**: `Papers/arxiv_2502_03073.lean` (`Papers.arxiv_2502_03073`)

## Formalization Notes

The notes below record two localized statement and typographical discrepancies observed while formalizing Mohammad Taha Shah, *A Note on Exact State Visit Probabilities in Two-State Markov Chains* (`arXiv:2502.03073v2`, `ArticleTemplate.tex`). Neither item affects the main result, Theorem 1 (Equations (1)–(3)), which holds as stated for all two-state Markov chains and all horizons $N \ge 1$. All Lean declarations cited below live in `namespace Papers.arxiv_2502_03073`.

---

### 1. Even-Midpoint Boundary for $c_3(k, N)$ in Proof Commentary

- **Source location**: `arXiv:2502.03073v2`, Section 2, Proof of Theorem 1, `ArticleTemplate.tex` line 162.
- **Note**: Theorem 1 (line 134) defines the third summation upper limit as
  $$c_3(k, N) = \min(k, N - k - 1).$$
  In the concluding paragraph of the proof (line 162), the prose groups all three upper limits under the threshold $(N + 1) / 2$ and writes:
  > "When $k < \frac{N+1}{2}$, $c_1(k,N) = \min(k,N-k)=k$, $c_2(k,N) = \min(k-1,N-k)=k-1$, and $c_3(k,N) = \min(k,N-k-1)=k$."

  For $c_1(k, N)$ and $c_2(k, N)$, the threshold $k < (N + 1) / 2$ (equivalently $2k \le N$ for integers $k, N$) is exact. For $c_3(k, N)$, however, when $N = 2k$ is even with $k \ge 1$ (for instance at the Section 3 example parameters $k = 4, N = 8$, where $4 < (8 + 1) / 2 = 4.5$), one has
  $$c_3(k, 2k) = \min(k, 2k - k - 1) = k - 1 \ne k.$$
  The sharp threshold for $c_3(k, N)$ is $k < N / 2$ ($2k + 1 \le N$), where $c_3(k, N) = k$, versus $N / 2 \le k$ ($N \le 2k$), where $c_3(k, N) = N - k - 1$. Notice that in sum $M$ of Equation (3), an extra $j = k$ summand at $N = 2k$ would carry the binomial factor $\binom{N - k - 1}{j} = \binom{k - 1}{k} = 0$, and Theorem 1 itself uses $c_3(k, N) = \min(k, N - k - 1)$ directly, so Equation (3) is completely unaffected.
- **Lean counterexample**: `Papers.arxiv_2502_03073.visitSumBoundThree_two_mul_discrepancy` and `Papers.arxiv_2502_03073.visitSumBoundThree_four_eight` in `Papers/arxiv_2502_03073/VisitFormula.lean`.
- **Lean amended statements**: `Papers.arxiv_2502_03073.visitSumBoundThree_eq_left_of_lt_half_even` and `Papers.arxiv_2502_03073.visitSumBoundThree_eq_right_of_half_le_even` in `Papers/arxiv_2502_03073/VisitFormula.lean`.

---

### 2. Typographical Subscripts and Exponent on the Right-Hand Side of Equation (6)

- **Source location**: `arXiv:2502.03073v2`, Section 3 (Example), Equation (6), `ArticleTemplate.tex` lines 219–221.
- **Note**: For $k = 4$ and $N = 8$, Equation (6) expands the $X$ summation of Equation (4) as:
  $$\sum_{j=1}^{4} \binom{3}{j-1} p_{11}^{4-j} p_{10}^j \times \binom{3}{j-1} p_{01}^{j-1} p_{00}^{4-j} = p_{11}^3 p_{10} \times p_{00}^3 + 3p_{11}^2 p_{10}^2 \times 3p_{01}p_{11}^2 + 3p_{11} p_{10}^3 \times 3p_{01}^2p_{11} + p_{10}^4 \times p_{01}.$$
  Evaluating the left-hand side term-by-term for $j = 1, 2, 3, 4$ (and comparing with the twenty path weights displayed in Figure 2, lines 171–209) gives
  $$p_{11}^3 p_{10} p_{00}^3 + (3 p_{11}^2 p_{10}^2)(3 p_{01} p_{00}^2) + (3 p_{11} p_{10}^3)(3 p_{01}^2 p_{00}) + p_{10}^4 p_{01}^3.$$
  On the printed right-hand side of Equation (6), $p_{11}^2$ appears in place of $p_{00}^2$ for $j = 2$, $p_{11}$ appears in place of $p_{00}$ for $j = 3$, and $p_{01}$ appears in place of $p_{01}^3$ for $j = 4$. On the symmetric Markov chain with $p_{00} = p_{01} = p_{10} = p_{11} = 1/2$, the true event probability and left-hand side equal $20 / 128 = 5 / 32$, whereas the printed right-hand side evaluates to $23 / 128$; on the asymmetric interior Markov chain with $(p_{00}, p_{01}, p_{10}, p_{11}) = (1/4, 3/4, 1/2, 1/2)$, the true probability is $17 / 128$ whereas the printed right-hand side evaluates to $319 / 1024$.
- **Lean counterexamples**: `Papers.arxiv_2502_03073.exists_markovChain_counterexample_eq_three_printed_rhs` in `Papers/arxiv_2502_03073/VisitProbability.lean` (on a genuine two-state Markov chain with strictly interior initial and transition probabilities), together with `Papers.arxiv_2502_03073.condVisitSumX_four_eight_half_ne_printed` and `Papers.arxiv_2502_03073.condVisitSumX_four_eight_asymmetric_ne_printed` in `Papers/arxiv_2502_03073/VisitFormula.lean`.
- **Lean amended statements**: `Papers.arxiv_2502_03073.markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq` in `Papers/arxiv_2502_03073/VisitProbability.lean`, `Papers.arxiv_2502_03073.condVisitSumX_four_eight_eq` in `Papers/arxiv_2502_03073/VisitFormula.lean`, and `Papers.arxiv_2502_03073.sum_prod_binaryTrajectories_seven_one_zero_four` in `Papers/arxiv_2502_03073/PathEnumeration.lean`.

## Source & Attribution

- **Title**: *A Note on Exact State Visit Probabilities in Two-State Markov Chains*
- **Author(s)**: Mohammad Taha Shah
- **Copyright**: Copyright © 2025 Mohammad Taha Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03073 (`arXiv:2502.03073v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Foundations

This directory contains a complete, unconditional formalization in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2502.03073v2`, with all declarations housed inside `namespace Papers.arxiv_2502_03073`. No external megatheorems, open conjectures, or conditional hypotheses are used, and every section of the paper is formalized.

In the paper's trajectory convention (Section 2, lines 103 and 155), choosing the initial state $X_0 \in \{S_0, S_1\}$ is counted as the first visit, followed by $N - 1$ homogeneous Markov transitions $(X_0, X_1, \dots, X_{N-1})$ for $N \ge 1$. Two-state Markov chains are modeled directly on `Fin 2` ($0$ representing $S_0$ and $1$ representing $S_1$) via `TauCeti.Probability.markovChainLaw ν κ` for an arbitrary initial probability measure `ν : Measure (Fin 2)` (`[IsProbabilityMeasure ν]`) and Markov transition kernel `κ : Kernel (Fin 2) (Fin 2)` (`[IsMarkovKernel κ]`), with state-visit counts given by `TauCeti.visitCount ω l N`. All main identities are also transferred to arbitrary sample-space realizations via `ProbabilityTheory.HasLaw` and specialized to row-stochastic transition matrices `Matrix.rowStochastic ℝ≥0 (Fin 2)`.

## Section-to-Module Mapping

All Lean declarations below reside in `namespace Papers.arxiv_2502_03073`:

| Paper section | Source items (`ArticleTemplate.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Proof combinatorics) & Section 3 (Path table) | Weak-composition count $\binom{m+n-1}{n-1}$ (line 157); binary transition-set path counts across $(X_0, X_{N-1}) \in \{S_0, S_1\}^2$ (lines 153–161); Figure 2 ($N = 8, k = 4$) and weak compositions of $2$ into $2$ parts (lines 165–230) | `Papers/arxiv_2502_03073/PathEnumeration.lean` | `card_weakCompositions`, `weakCompositions_two_two`, `binaryTrajectories`, `binaryTransitionSetPaths`, `card_binaryTransitionSetPaths_one_zero`, `card_binaryTransitionSetPaths_one_one`, `card_binaryTransitionSetPaths_zero_one`, `card_binaryTransitionSetPaths_zero_zero`, `sum_prod_binaryTrajectories_one_zero`, `card_binaryTrajectories_seven_one_zero_four` |
| Section 2 (Closed-form sums) & Section 3 (Algebraic expansion) | Summation upper limits $c_1, c_2, c_3$ and midpoint regimes (lines 133–134, 162); interior sums $X, Y, L, M$ (Equations (4)–(5)); piecewise formulas $\mathbb{P}_1(k, N \mid S_1)$ (Equation (2)), $\mathbb{P}_2(k, N \mid S_0)$ (Equation (3)), and $\mathbb{P}(N_1 = k \mid N)$ (Equation (1)); $N = 2, k = 1$ check (line 103); $k = 4, N = 8$ expansion (Equation (6)) | `Papers/arxiv_2502_03073/VisitFormula.lean` | `visitSumBoundOne`, `visitSumBoundTwo`, `visitSumBoundThree`, `condVisitSumX`, `condVisitSumY`, `condVisitSumL`, `condVisitSumM`, `condVisitProbOne`, `condVisitProbZero`, `exactVisitProb`, `exactVisitProb_swap`, `condVisitSumX_four_eight_eq` |
| Section 1, Section 2 (Main theorem), & Section 3 (Markov chain example) | Exact state-visit probability theorem (Theorem 1, Equations (1)–(3)); endpoint-resolved conditional identities (Equations (4)–(5)); adaptation to state $S_0$ (lines 83, 103); $N = 2, k = 1$ identity (line 103); $N = 8, k = 4$ path-law identity (Equation (6), Figure 2) and interior Markov-chain witnesses | `Papers/arxiv_2502_03073/VisitProbability.lean` | `markovChainLaw_real_visitCount_one_eq`, `HasLaw.real_visitCount_one_eq`, `markovChainLaw_toKernel_real_visitCount_one_eq`, `markovChainLaw_dirac_one_real_visitCount_eq`, `markovChainLaw_dirac_zero_real_visitCount_eq`, `markovChainLaw_real_visitCount_zero_eq`, `markovChainLaw_dirac_one_real_visitCount_four_eight_and_last_zero_eq` |
