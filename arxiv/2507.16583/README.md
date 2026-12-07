# SASH: Decoding Community Structure in Graphs (`arXiv:2507.16583v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Allison Beemer and Jessalyn Bolkema, *SASH: Decoding Community Structure in Graphs* (`arXiv:2507.16583v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **`PaperLib/InformationTheory/Coding/AsymmetricDiscrepancy.lean`** — Binary asymmetric channel (BAC) mismatch counts $d_{a,b}(y, x)$, discrepancy weight $\gamma_{p,q} = \log_{q/(1-p)}(p/(1-q))$, asymmetric discrepancy $\delta_{p,q}(y, x) = \gamma_{p,q}\,d_{1,0}(y, x) + d_{0,1}(y, x)$, memoryless BAC likelihood $P_{p,q}(y \mid x)$, maximum-likelihood decoding equivalence, and minimum code discrepancy $\delta_{p,q}(C)$ (`Theorem 2.3`, `Definition 2.4`, `Lemma 2.5`).
- **`Papers/arxiv_2507_16583/CommunityCode.lean`** — Strict upper-triangular adjacency representation `graphUpperEquiv` between `SimpleGraph (Fin n)` and $\mathbb{F}_2^{\binom{n}{2}}$ (bridged to `SimpleGraph.adjMatrix`), disjoint-clique cluster graphs `IsClusterGraph` (bridged to `SimpleGraph.IsClique` and $P_3$-freeness), community codes $C_{n,m}$ (`Definition 2.1`), and the complete classification of $C_{4,1}$ (15 codewords across five isomorphism families) and $C_{4,2}$ (4 codewords, no isolated vertices) (`Example 2.2`, `Figure 1`).
- **`Papers/arxiv_2507_16583/CodeParameters.lean`** — Nonlinearity of $C_{n,m}$ for $n \ge 3$ and $1 \le m \le n$ (`Lemma 3.1`), Bell number (`Nat.bell`) and Stirling number of the second kind formulas for $|C_{n,1}|$ (`Lemma 3.2`), $m$-associated Bell number and $m$-associated Stirling formulas for $|C_{n,m}|$ (`Lemma 3.3`), weight distributions of $C_{4,1}$ and $C_{4,2}$ and `Nat.Partition`-based partition-type enumeration for `Table 1` (`Example 3.4`), non-injectivity of the partition-type weight map on $n = 12$ (`Remark 3.5`), and vanishing asymptotic rate as $n \to \infty$ for fixed $m$ (`Lemma 3.6`) and $m = \lceil n/k \rceil$ (`Corollary 3.7`).
- **`Papers/arxiv_2507_16583/MinimumDiscrepancyLower.lean`** — BAC maximum-likelihood decoding equivalence on community codes (`Theorem 2.3`, `Definition 2.4`, `Lemma 2.5`), exact intersection-matrix formulas for $d_{0,1}$ and $d_{1,0}$ between cluster-graph codewords, explicit fiber-partition discrepancy calculations, and the general lower bound $\delta_{p,q}(C_{n,m}) \ge \min\{m^2, (1 + \gamma_{p,q}) m\}$ for $n \ge 2m$ (`Theorem 3.8`).
- **`Papers/arxiv_2507_16583/MinimumDiscrepancy.lean`** — Matching upper bound $\delta_{p,q}(C_{n,m}) \le \min\{m^2, (1 + \gamma_{p,q}) m\}$ and exact identity for $n \ge 3m + 1$ (`Theorem 3.9`, `Corollary 3.10`), exact minimum discrepancy formulas for $n < 2m$, $2m < n < 3m$, $n = 2m$, and $n = 3m$ (`Theorem 3.11`), and exact formulas with rational enclosures and minimality uniqueness for $C_{16,m}$ at $p = 0.1, q = 0.3$ (`Example 3.12`).
- **`Papers/arxiv_2507_16583/SashDecoder.lean`** — Achievable codeword weight spectrum $L$, partition-type index $P_{n,m}(W)$, radial weight-difference pruning inequality, deterministic state-machine model of the SASH decoder (`Section IV`, `Algorithm 1`), exact $\min$/$\operatorname{argmin}$ candidate-selection equivalence, finite termination in at most $\binom{n}{2} + 1$ shells, discrepancy dominance over arbitrary per-type candidate samples (including pruned shells), and global minimum-discrepancy / maximum-likelihood optimality under exhaustive shell or partition-type search.
- **`Papers/arxiv_2507_16583/Errata.lean`** — Compiling counterexamples, universal refutations, and adjusted formulations for the initial conditions of $B_m(n)$ in `Lemma 3.3` and the omitted $m \ge 2$ hypothesis at $n = 2m, 3m$ in `Theorem 3.11` (see [Formalization Notes](#formalization-notes)).
- **`Papers/arxiv_2507_16583.lean`** — Umbrella module re-exporting all formalization modules above.

## Scope

- Every mathematical definition, lemma, proposition, theorem, corollary, example, remark, and algorithm specification in Sections II–IV of `arXiv:2507.16583v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with compiling counterexamples, universal refutations, and adjusted formulations for the two boundary-condition discrepancies in `Lemma 3.3` and `Theorem 3.11` documented in [Formalization Notes](#formalization-notes).
- **BAC parameter domain (`Definition 2.4`, `Remark 2.6`)**: Whereas `Definition 2.4` and `Remark 2.6` state the channel parameter assumption as $p \le q$ and $0 < p + q < 1$, the formalization restricts this assumption to $0 < p$ (i.e., $0 < p \le q$ and $p + q < 1$) so that `bacDiscrepancyWeight p q = Real.logb (q / (1 - p)) (p / (1 - q))` (Equation (2)) is well-defined and finite in $\mathbb{R}$ without evaluating `Real.logb` at $0$.
- Section V (`Simulations`, `Figures 2–3`) presents empirical Monte Carlo accuracy and Adjusted Rand Index (ARI) measurements on planted-partition instances and Zachary's Karate Club rather than mathematical theorems, and is outside the scope of formal proof.

## Formalization Notes

### Formalization notes: `arXiv:2507.16583v1`

This document records statements in the compiled source of Allison Beemer and Jessalyn Bolkema, *SASH: Decoding Community Structure in Graphs* (`arXiv:2507.16583v1`, `ISTC_FINAL.tex`), that require minor boundary-condition corrections under the paper's standing parameter assumptions ($n \ge 2$, $1 \le m \le n$, $p \le q$, and $0 < p + q < 1$, restricted in the formalization to $0 < p$ so that `bacDiscrepancyWeight p q` is finite in $\mathbb{R}$).

### 1. Initial Conditions in the Recurrence for $B_m(n)$ (`Section III`, `Lemma 3.3`, `ISTC_FINAL.tex`, lines 520–525)

- **Compiled statement**: For $m > 1$ and $n \ge m$, Lemma 3.3 defines $B_m(n) := \sum_{k=1}^n S_m(n,k) = |C_{n,m}|$ and states the recurrence
  $$B_m(n) = \sum_{k=0}^{n-m} \binom{n-1}{k} B_m(k)$$
  with initial values $B_m(0), \ldots, B_m(m-2) = 0$ and $B_m(m-1) = 1$.
- **Note**: Because $B_m(k)$ counts partitions of $[k]$ into blocks of size at least $m$, the empty set $[0]$ admits a unique partition (the empty partition, whose blocks vacuously have size $\ge m$), so $B_m(0) = 1$, whereas for $1 \le k \le m - 1$ no such partition exists, so $B_m(k) = 0$. Evaluating the recurrence at $n = m$ yields $B_m(m) = \binom{m-1}{0} B_m(0) = B_m(0)$, so setting $B_m(0) = 0$ produces $B_m(m) = 0 \neq 1 = |C_{m,m}|$ for every $m \ge 2$ (and at $m = 2$, $|C_{1,2}| = 0$ and $|C_{2,2}| = 1$, whereas the stated initial values give $B_2(1) = 1$ and $B_2(2) = 0$).
- **Counterexamples, refutation, and adjusted formulation (`Papers/arxiv_2507_16583/Errata.lean`, `Papers/arxiv_2507_16583/CodeParameters.lean`)**:
  - `lemma_3_3_initial_condition_counterexample` exhibits the discrepancy at $m = 2$ for $n = 1, 2$ using the paper's initial values (`paperAssocBellNumber`), while `lemma_3_3_paper_recurrence_ne_self` and `not_lemma_3_3_paper_recurrence` prove that $|C_{m,m}| \neq B_m^{\mathrm{paper}}(m)$ for every $m \ge 2$.
  - `lemma_3_3_sharp_repair` (`assocBellNumber_zero`, `assocBellNumber_eq_zero_of_lt`, `assocBellNumber_eq_sum_choose`, `communityCodeFinset_card_eq_assocBellNumber`) proves that with $B_m(0) = 1$ and $B_m(1) = \cdots = B_m(m-1) = 0$, the recurrence $B_m(n) = \sum_{k=0}^{n-m} \binom{n-1}{k} B_m(k)$ holds for all $n \ge m \ge 2$ and equals $|C_{n,m}| = \sum_{k=1}^n S_m(n,k)$.

### 2. Omitted Hypothesis $m \ge 2$ at $n = 2m$ and $n = 3m$ (`Section III`, `Theorem 3.11`, `ISTC_FINAL.tex`, lines 849–859)

- **Compiled statement**: Theorem 3.11 states that for $2m < n < 3m$, $\delta(C_{n,m}) = \min\{(n-m-1)+\gamma m, m(n-m)\}$, and at $n = 2m, 3m$,
  $$\delta(C_{2m,m}) = \min\{2(m-1)(1+\gamma), m^2\}, \qquad \delta(C_{3m,m}) = \min\{2(m-1)(1+\gamma), m^2, 2m-1+\gamma m\},$$
  without assuming $m \ge 2$ (the paper's standing parameter range in Definition 2.1, line 394, is $1 \le m \le n$).
- **Note**: When $m = 1$ (and $0 < p \le q$, $p + q < 1$), the factor $2(m-1)(1+\gamma)$ vanishes, so both right-hand sides evaluate to $0$ at $n = 2m = 2$ and $n = 3m = 3$. However, $C_{2,1}$ contains two distinct codewords ($0$ and $1$) at BAC discrepancy $\delta_{p,q}(1, 0) = \gamma_{p,q} \ge 1$ and $\delta_{p,q}(0, 1) = 1$, so $\delta_{p,q}(C_{2,1}) = 1$, and similarly $C_{3,1}$ has $\delta_{p,q}(C_{3,1}) = 1$.
- **Counterexamples, refutations, and adjusted formulation (`Papers/arxiv_2507_16583/Errata.lean`, `Papers/arxiv_2507_16583/MinimumDiscrepancy.lean`)**:
  - `theorem_3_11_two_mul_counterexample` and `theorem_3_11_three_mul_counterexample` prove that for every BAC with $0 < p \le q$ and $p + q < 1$, $\delta_{p,q}(C_{2,1}) = \delta_{p,q}(C_{3,1}) = 1$ while the unguarded formulas evaluate to $0$, and `not_theorem_3_11_two_mul_unrestricted` / `not_theorem_3_11_three_mul_unrestricted` refute the unrestricted $1 \le m$ statements.
  - `theorem_3_11_sharp_repair` (`bacMinDiscrepancy_communityCode_two_mul`, `bacMinDiscrepancy_communityCode_three_mul`) proves that under the sharp hypothesis $m \ge 2$, both exact minimum-discrepancy identities hold for all $0 < p \le q$ with $p + q < 1$.

## Source & Attribution

- **Title**: *SASH: Decoding Community Structure in Graphs*
- **Author(s)**: Allison Beemer, Jessalyn Bolkema
- **Copyright**: Copyright © 2025 Allison Beemer, Jessalyn Bolkema (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16583 (`arXiv:2507.16583v1`); arXiv cs.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
