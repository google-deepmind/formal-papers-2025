# Formalization of `arXiv:2505.12243v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ilan Adler, Richard M. Karp, and Sheldon M. Ross,
*Improved Bounds on the Probability of a Union and on the Number of Events that Occur*
(`arXiv:2505.12243v1`, submitted `2025-05-18`; compiled TeX scope:
`main.tex` lines 1–338 up to `\end{document}`, ignoring post-`\end{document}`
draft material in lines 339–550).

All declarations are isolated inside `namespace Papers.arxiv_2505_12243` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line references below refer to the compiled LaTeX source
`main.tex` (lines 1–338, submitted `2025-05-18`, `arXiv:2505.12243v1`).

### 1. Omitted $(-1)^{r+k}$ Sign in Remark 2 (Galambos–Mărgăritescu Equivalence)

- **Source location**: `arXiv:2505.12243v1`, Section 3, second Remark (`main.tex:158–159`).
- **Printed statement**: The remark states that in Galambos & Simonelli (1996) / Mărgăritescu
  (1994), the coefficient $\sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}}$ is
  replaced by
  $$\frac{\sum_{j=0}^{k-r} (-1)^j \binom{r+j-1}{r-1} \binom{n}{r+j} - 1}{\binom{n}{k+1}},$$
  and asserts that these two expressions are identical.
- **Note**: Evaluating Lemma 2 (`lem:basic_identity`) at $m = n$ gives
  $$\sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} \binom{n}{j} - 1 = (-1)^{r+k} \sum_{i=1}^r \binom{k-i}{r-i} \binom{n-i}{k-i+1}.$$
  Dividing by $\binom{n}{k+1}$ and substituting $j' = j - r$ yields
  $$\frac{\sum_{j=0}^{k-r} (-1)^j \binom{r+j-1}{r-1} \binom{n}{r+j} - 1}{\binom{n}{k+1}} = (-1)^{r+k} \sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}}.$$
  Thus the printed numerator carries an extra sign factor $(-1)^{r+k}$ (it is negative whenever
  $r + k$ is odd, whereas $\sum_{i=1}^r \binom{k-i}{r-i} \frac{\binom{k+1}{i}}{\binom{n}{i}} > 0$).
  For instance, for $(n, r, k) = (3, 1, 2)$ (satisfying $1 \le r \le k < n$), the Theorem 3
  coefficient equals $\sum_{i=1}^1 \binom{1}{0} \frac{\binom{3}{1}}{\binom{3}{1}} = 1$, whereas
  the printed unsigned fraction equals $\frac{\binom{3}{1} - \binom{3}{2} - 1}{\binom{3}{3}} = -1$.
- **Formalization**: Both the exact signed identity (`galambos_margaritescu_identity`) and the
  explicit $(n, r, k) = (3, 1, 2)$ counterexample to the unsigned equality
  (`galambos_margaritescu_printed_sign_counterexample`) are proved in
  [`TailBounds.lean`](Papers/arxiv_2505_12243/TailBounds.lean).

### 2. Un-summed vs. Summed Expectation Identity in the Proof of Lemma 5

- **Source location**: `arXiv:2505.12243v1`, Subsection 3.1, Proof of Lemma 5 (`main.tex:246`, Eq. `(r2)`).
- **Printed statement**: For a single fixed tuple $i_1 < \cdots < i_k$, Eq. `(r2)` writes
  $$\mathbb{E}\!\left[\max_{r > i_k} P(B_{i_1} \cdots B_{i_k} B_r)\right] = \frac{1}{\binom{n}{k}} \sum_{r_1 < \cdots < r_k} \mathbb{E}\!\left[\max_r P(A_{r_1} \cdots A_{r_k} A_r)\right].$$
- **Note**: For a single fixed $k$-tuple $(i_1 < \cdots < i_k)$ in a random permutation
  $p_1, \ldots, p_n$, the set $\{p_{i_1}, \ldots, p_{i_k}\}$ is uniformly distributed over all
  $k$-subsets $\{r_1 < \cdots < r_k\}$, *however* the condition $r > i_k$ on the left-hand side
  requires $p_r$ to follow $p_{i_k}$ (the *last* of $p_{i_1}, \ldots, p_{i_k}$ in the permutation),
  whereas the maximum on the right-hand side is over all indices following *all* of $r_1, \ldots, r_k$.
  For example, when $n = 2$, $k = 1$, $P = \mathrm{Measure.dirac}\,()$, $A_0 = A_1 = \Omega$, and
  $I = \{1\}$, the tail $\{r \in \mathrm{Fin}\,2 \mid 1 < r\}$ is empty so the left-hand side is
  $0$, whereas the right-hand side equals $\frac{1}{2} \neq 0$.
  Because the element at position $i_k$ is equally likely to be any of the $k$ elements of
  $\{p_{i_1}, \ldots, p_{i_k}\}$ and the sum over all $i_1 < \cdots < i_k$ covers every $k$-subset
  of positions, the identity holds *after summing over all $i_1 < \cdots < i_k$*:
  $$\sum_{i_1 < \cdots < i_k} \mathbb{E}\!\left[\max_{r > i_k} P(B_{i_1} \cdots B_{i_k} B_r)\right] = \sum_{r_1 < \cdots < r_k} \mathbb{E}\!\left[\max_r P(A_{r_1} \cdots A_{r_k} A_r)\right],$$
  which is precisely the identity required to deduce Lemma 5 (`lem:w_bound`) from Eq. `(r1)`.
- **Formalization**: [`RandomPermBounds.lean`](Papers/arxiv_2505_12243/RandomPermBounds.lean) proves the exact summed
  permutation-reindexing identity `tailMaxInterSum_comp_perm_eq`, the repaired summed expectation
  identity `expected_tailMaxInterSum_comp_perm_eq`, the explicit $(n, k) = (2, 1)$ counterexample
  `unsummed_eq_r2_counterexample` to un-summed Eq. `(r2)`, and Lemma 5
  (`expected_sub_one_choose_ge_avgPermTailBound`).

### 3. Numerical Discrepancy in the Section 3 Example Table for Theorem 5

- **Source location**: `arXiv:2505.12243v1`, Subsection 3.1, Example table (`main.tex:306–307`).
- **Printed statement**: For $n = 6$, $r = 1$, $k = 2$, and events with $j$-way product
  probabilities $P(A_{i_1} \cdots A_{i_j}) = \alpha_{i_1} \cdots \alpha_{i_j}$ ($j \le k + 1 = 3$)
  where $\alpha_t = \frac{t + 18}{100}$ ($t = 1, \ldots, 6$), the table reports for Theorem 5
  (`thm:av_perm`) a lower bound on $\mathbb{E}[\binom{X-1}{2}]$ of `.1896` and a lower bound on
  $P(X \ge 1)$ of `.7871`.
- **Note**: In the mutually independent Bernoulli realization (`exampleMeasure`, `exampleEvent`)
  with probabilities $0.19, 0.20, 0.21, 0.22, 0.23, 0.24$, the exact union probability is
  $$P(X \ge 1) = 1 - \prod_{t=1}^6 (1 - \alpha_t) = \frac{1197392257}{1562500000} \approx 0.76633104448 < 0.7871,$$
  so `0.7871` cannot be a valid lower bound on $P(X \ge 1)$ (while the true Theorem 5 bound
  `bonferroni_avgPerm_lower` is proved valid for all probability spaces). Exact rational evaluation
  of the Theorem 5 sum $\sum_{r_1 < r_2} \sum_{s=1}^4 W_s(r_1, r_2) \frac{2}{(2+s)(1+s)}$ gives
  $$\frac{129023}{1250000} = 0.1032184, \qquad S_1 - S_2 + \frac{129023}{1250000} = \frac{437949}{625000} = 0.7007184 \le P(X \ge 1).$$
  (Note: the table's rows for Eq. (1) (`0.5975`, `0.7955`), Theorem 3 (`39603/400000 = 0.0990075`,
  `278603/400000 = 0.6965075`), and Theorem 4 (`0.10572`, `0.70322`) match the exact rational
  values to 4 decimal places.)
- **Formalization**: Both the general 3-way product evaluation (`example_partial_product_bounds`),
  the independent-model evaluation (`example_indep_model_bounds`), and the inequality
  $P(X \ge 1) < 0.7871$ (`example_table_thm5_counterexample`) are proved in
  [`Example.lean`](Papers/arxiv_2505_12243/Example.lean).

## Source & Attribution

- **Title**: *Improved Bounds on the Probability of a Union and on the Number of Events that Occur*
- **Author(s)**: Ilan Adler, Richard M. Karp, Sheldon M. Ross
- **Copyright**: Copyright © 2025 Ilan Adler, Richard M. Karp, Sheldon M. Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12243 (`arXiv:2505.12243v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2505_12243.lean`](Papers/arxiv_2505_12243/): top-level module importing all five paper leaves.
- [`Defs.lean`](Papers/arxiv_2505_12243/Defs.lean): integer binomial convention `intChoose`, intersection sums `sumInterProb` ($S_j$), truncated inclusion-exclusion sums `bonferroniPartialSum`, ordered tail index sets `tailTuples`, tail maximum intersection sums `tailMaxInterSum`, $s$-th largest tail intersection probabilities `kthLargestTailInterProb`, and random-permutation tail bound `avgPermTailBound`.
- [`Identities.lean`](Papers/arxiv_2505_12243/Identities.lean): indicator and expectation identities (`lem:idendity`, `Theorem 1`, `lem:basic_identity`, `thm:bounds_k`, and classical Bonferroni bounds `eq:inc_exc`).
- [`TailBounds.lean`](Papers/arxiv_2505_12243/TailBounds.lean): $S_{k+1}$-based bounds (`lem:BB`, `thm:Benf`), stringency and Galambos–Mărgăritescu equivalence remarks, and individual-intersection tail maximum bounds (`eq:r_max`, `thm:r_max`).
- [`RandomPermBounds.lean`](Papers/arxiv_2505_12243/RandomPermBounds.lean): random-permutation bounds for $P(X \ge 1)$ (`eq:r1_permu`, `lem:perm`, repaired Eq. `(r2)` and counterexample, `lem:w_bound`, and `thm:av_perm`).
- [`Example.lean`](Papers/arxiv_2505_12243/Example.lean): Section 3 worked example ($n = 6$, $r = 1$, $k = 2$, $\alpha_t = (t+18)/100$) both under general 3-way product intersections and on the concrete `Measure.pi` of `ProbabilityTheory.bernoulliMeasure` on `Fin 6 → Bool`, plus verification of the printed table discrepancy.

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration | Module | Carrier / Setup | Main Result | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Integer binomial $\binom{t}{s}$ | `main.tex:63` | `intChoose` | `Defs.lean` | `ℤ → ℤ → ℤ` | Returns `Nat.choose` for `0 ≤ s ≤ t` and `0` otherwise | Exact paper convention |
| Intersection sum $S_j$ | `main.tex:45–46` | `sumInterProb` | `Defs.lean` | `Measure Ω`, `Fin n → Set Ω`, `Finset.powersetCard` | $\sum_{I \subseteq \mathrm{Fin}\,n,\, \lvert I\rvert=j} P(\bigcap_{i \in I} A_i)$ | Permutation-invariant |
| Truncated sum $\sum_{j=r}^k (-1)^{r+j}\binom{j-1}{r-1}S_j$ | `main.tex:54` | `bonferroniPartialSum` | `Defs.lean` | `Measure Ω`, `Fin n → Set Ω` | Alternating inclusion-exclusion partial sum | General `r`, `k` |
| Tail index sets $T(r_1,\ldots,r_{k+1-i})$ | `main.tex:179–181` | `tailTuples`, `tailMaxInterSum` | `Defs.lean` | `Finset (Fin n)` | Sum of $\max_{T} P(\bigcap_{r \in R \cup T} A_r)$ over $k+1-i$ prefixes | Exact paper definition |
| Order-statistic tail sum | `main.tex:231–237` | `kthLargestTailInterProb`, `avgPermTailBound` | `Defs.lean` | `Fintype.orderStatistic` | $\sum_{\lvert R\rvert=k} \sum_{s=0}^{n-k-1} W_{s+1}(R)\frac{k}{(k+s+1)(k+s)}$ | 0-indexed `Fin` in Lean |
| Lemma 1 (`lem:idendity`) | `main.tex:67–74` | `indicator_ge_eq_alternating_choose` | `Identities.lean` | `CommRing R`, `0 < r`, `m : ℕ` | $I\{m \ge r\} = \sum_{j=r}^m (-1)^{r+j}\binom{j-1}{r-1}\binom{m}{j}$ | Proved by induction on `r` |
| Theorem 1 (Inclusion-Exclusion) | `main.tex:91–94` | `prob_eventCount_ge_eq_inclusion_exclusion` | `Identities.lean` | `IsFiniteMeasure P`, `eventCount A`, `0 < r` | $P(X \ge r) = \sum_{j=r}^n (-1)^{r+j}\binom{j-1}{r-1} S_j$ | Via `E[\binom{X}{j}] = S_j` |
| Lemma 2 (`lem:basic_identity`) | `main.tex:100–106` | `alternating_choose_tail_eq_intChoose`, `alternating_choose_tail_eq` | `Identities.lean` | `CommRing R`, `m, k, r : ℕ`, `r ≤ k` | $\sum_{j=k+1}^m (-1)^j \binom{j-1}{r-1}\binom{m}{j} = (-1)^{k+1}\sum_{i=1}^r \binom{k-i}{r-i}\binom{m-i}{k-i+1}$ | Proved by induction on `m` |
| Theorem 2 (`thm:bounds_k`) | `main.tex:126–130` | `prob_eventCount_ge_eq_partial_add_remainder` | `Identities.lean` | `IsFiniteMeasure P`, `0 < r`, `r ≤ k` | $P(X \ge r) = \mathrm{bonferroniPartialSum} + (-1)^{r+k+1}\sum_{i=1}^r \binom{k-i}{r-i}\mathbb{E}[\binom{X-i}{k-i+1}]$ | Exact remainder formula |
| Eq. (1) (`eq:inc_exc`) | `main.tex:51–55, 134–135` | `bonferroniPartialSum_le_prob_eventCount_ge`, `prob_eventCount_ge_le_bonferroniPartialSum` | `Identities.lean` | `IsFiniteMeasure P`, `0 < r`, `r ≤ k` | Lower (`r+k` odd) and upper (`r+k` even) classical Bonferroni bounds | Immediate from Theorem 2 |
| Lemma 3 (`lem:BB`) | `main.tex:137–140` | `expected_sub_choose_ge_ratio_sumInterProb`, `expected_intChoose_sub_ge_ratio_sumInterProb` | `TailBounds.lean` | `IsFiniteMeasure P`, `i ≤ k` and `i ≤ n` (`Nat.choose`); `i ≤ n` (`intChoose`) | $\mathbb{E}[\binom{X-i}{k+1-i}] \ge \frac{\binom{k+1}{i}}{\binom{n}{i}} S_{k+1}$ | Both `Nat.choose` and `intChoose` forms |
| Theorem 3 (`thm:Benf`) | `main.tex:145–149` | `bonferroni_benf_lower`, `bonferroni_benf_upper` | `TailBounds.lean` | `IsFiniteMeasure P`, `0 < r`, `r ≤ k`, `r ≤ n` | Sharpened $S_{k+1}$ lower (`r+k` odd) and upper (`r+k` even) bounds | Combines Theorem 2 + Lemma 3 |
| Remark 1 (Stringency) | `main.tex:154–156` | `bonferroni_benf_eq_of_all_univ`, `bonferroni_benf_most_stringent` | `TailBounds.lean` | `IsProbabilityMeasure P`, `0 < r ≤ k < n` | Equality at $P(X=n)=1$; $\alpha \le \alpha_{\mathrm{Thm}\,3}$ for any valid coefficient $\alpha$ | Formalizes optimality remark |
| Remark 2 (Galambos–Mărgăritescu) | `main.tex:158–160` | `galambos_margaritescu_identity`, `galambos_margaritescu_printed_sign_counterexample` | `TailBounds.lean` | `0 < r`, `r ≤ k`, `k < n` | $\sum_{j=0}^{k-r}(-1)^j\binom{r+j-1}{r-1}\binom{n}{r+j} - 1 = (-1)^{r+k}\binom{n}{k+1}\sum_{i=1}^r \binom{k-i}{r-i}\frac{\binom{k+1}{i}}{\binom{n}{i}}$ | See `## Formalization Notes` item 1 |
| Eq. (`eq:r_max`) | `main.tex:183–192` | `expected_sub_choose_eq_sum_union`, `expected_sub_choose_ge_tailMaxInterSum` | `TailBounds.lean` | `IsFiniteMeasure P`, `1 ≤ i`, `i ≤ k` | $\mathbb{E}[\binom{X-i}{k+1-i}] \ge \mathrm{tailMaxInterSum}\,P\,A\,k\,i$ | Via prefix-tail decomposition |
| Theorem 4 (`thm:r_max`) | `main.tex:196–208` | `bonferroni_tailMax_lower`, `bonferroni_tailMax_upper` | `TailBounds.lean` | `IsFiniteMeasure P`, `0 < r`, `r ≤ k` | Individual-intersection lower (`r+k` odd) and upper (`r+k` even) bounds | Combines Theorem 2 + `eq:r_max` |
| Eq. (`eq:r1_permu`) | `main.tex:216–221` | `expected_sub_one_choose_ge_max_tail` | `RandomPermBounds.lean` | `IsFiniteMeasure P`, `1 ≤ k`, `σ : Perm (Fin n)` | $\mathbb{E}[\binom{X-1}{k}] \ge \mathrm{tailMaxInterSum}\,P\,(A \circ \sigma)\,k\,1$ | Permutation-invariant $i=1$ bound |
| Lemma 4 (`lem:perm`) | `main.tex:225–228` | `perm_unique_last_after_all_prob` | `RandomPermBounds.lean` | `Equiv.Perm.uniformMeasure α`, `Disjoint I J`, `1 ≤ I.card`, `j₀ ∈ J` | Probability $j_0 \in J$ is unique in $J$ after all of $I$ is $\frac{k}{(k+s)(k+s-1)}$ | Partition into top-pair pieces |
| Lemma 5 (`lem:w_bound`) | `main.tex:234–238` | `expected_tailMaxInterSum_comp_perm_eq`, `unsummed_eq_r2_counterexample`, `expected_sub_one_choose_ge_avgPermTailBound` | `RandomPermBounds.lean` | `IsFiniteMeasure P`, `1 ≤ k` | $\mathbb{E}[\binom{X-1}{k}] \ge \mathrm{avgPermTailBound}\,P\,A\,k$ | See `## Formalization Notes` item 2 |
| Theorem 5 (`thm:av_perm`) | `main.tex:258–262` | `bonferroni_avgPerm_lower`, `bonferroni_avgPerm_upper` | `RandomPermBounds.lean` | `IsFiniteMeasure P`, `1 ≤ k` | Random-permutation lower (`k` even) and upper (`k` odd) bounds on $P(X \ge 1)$ | Combines Theorem 2 + Lemma 5 |
| Section 3 Example & Table | `main.tex:267–312` | `example_partial_product_bounds`, `example_indep_model_bounds`, `example_table_thm5_counterexample` | `Example.lean` | General 3-way product model + `Measure.pi` of `bernoulliMeasure` on `Fin 6 → Bool` | Exact rational values for $n=6, r=1, k=2, \alpha_t=(t+18)/100$ | See `## Formalization Notes` item 3 |
