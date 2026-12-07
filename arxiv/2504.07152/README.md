# Formalization of `arXiv:2504.07152v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, stochastic synthesis process,
lemmas, theorems, and probability bounds of Matthew Roughan, *"Evolutionary Generation of Random
Surreal Numbers for Benchmarking"* (`arXiv:2504.07152v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled preprint `arXiv:2504.07152v1` (`paper.tex`).

### 1. Interior Split Points Across Equal-Valued Parent Draws (Section 3, Algorithm 1, lines 310–337; Section 6, lines 714–729)

- **Source statement**: In Algorithm 1 (`paper.tex`, lines 318–333), each offspring draws a parent
  count $n_p \sim \mathrm{Poisson}(\lambda)$, samples $n_p$ parents independently with replacement
  from the previous clade $\mathcal{C}_{i-1}$ according to $w(g(x))$ (as used in the i.i.d.
  product $Z_k^{n_p}$ in the proof of Theorem 1, lines 427–432), sorts them into an ordered list
  $P$, draws $s \sim D_s(n_p)$ on $\{0, 1, \dots, n_p\}$, and sets
  $x_{ij} = \{P[1, \dots, s] \mid P[s + 1, \dots, n_p]\}$. Every generated form is treated as a
  valid short surreal number (Section 2, lines 165 and 171: no element of $X_R$ is $\le$ any
  element of $X_L$, i.e., `SetTheory.PGame.IsNumeric`), including in the Section 6 integer
  prevalence bound (lines 714–729).
- **Discrepancy under standing assumptions**: Whenever $n_p \ge 2$ i.i.d. draws select two forms of
  equal Conway value from $\mathcal{C}_{i-1}$ (for example, drawing $\bar{0} \in \mathcal{C}_0$
  twice when $\lambda > 0$ and $w(0) > 0$) and the split index $0 < s < n_p$ separates those equal
  values across $X_L$ and $X_R$ (for example, $n_p = 2$ and $s = 1$, which has probability $1/3$
  under $U(0, 2)$ and $1/2$ under $\mathrm{Bin}(2, 1/2)$), the literal cut produces
  $\{\bar{0} \mid \bar{0}\}$ (`SetTheory.PGame.star`), which violates $\forall x_L \in X_L,\,
  \forall x_R \in X_R,\, x_L < x_R$ and is therefore a non-numeric combinatorial pre-game rather
  than a surreal number.
- **Compiling counterexamples**:
  - `Papers.arxiv_2504_07152.not_isNumeric_splitForm_zero_zero_one` (`Splitting.lean`): proves
    `¬ SetTheory.PGame.IsNumeric (splitForm [0, 0] ⟨1, _⟩)`.
  - `Papers.arxiv_2504_07152.exists_not_isNumeric_mem_support_offspringPMF` (`Synthesis.lean`):
    proves that for every $\lambda > 0$, every $g^{(0)}_{\max} \in \mathbb{N}$, every weight $w$
    with $w(0) > 0$, and every split family $D_s$ with $D_s(2)(1) > 0$, literal `offspringPMF` from
    `initialClade g0Max` assigns strictly positive probability to a non-numeric pre-game.
- **Formalized resolution**:
  - For all generation-distribution results in Section 4 (Lemma 1 and Theorem 1), `generation`
    depends only on the combined parent set $P(x) = X_L \cup X_R$, so literal `splitForm` /
    `offspringPMF` satisfies Lemma 1 and Theorem 1 unconditionally on short pre-games. Moreover, in
    one step from any numeric short clade $\mathcal{C}$ (such as $\mathcal{C}_0$), boundary splits
    $s = 0$ and $s = n_p$ always produce valid short numeric integer surreals even when $P$
    contains duplicates, so the Section 6 lower bound
    $\mathbb{P}(x \in \mathbb{Z}) \ge \frac{2}{\lambda}(1 - e^{-\lambda}) - e^{-\lambda}$ already
    holds on literal `offspringPMF` (`poisson_uniform_int_prob_ge` in `SplittingIntegers.lean`).
  - Across multi-clade iterations, `numericSplitForm` (`Splitting.lean`) and `numericOffspringPMF` /
    `numericCladeStepPMF` (`Synthesis.lean`) group Conway-value ties $x \le P[s - 1]$ onto the left
    at interior cuts $0 < s < |P|$. We prove that `numericSplitForm` agrees with literal
    `splitForm` at $s = 0$, at $s = |P|$, and at every strict interior cut $\neg(P[s] \le P[s-1])$
    (`numericSplitForm_eq_splitForm_of_not_le`), preserves `IsShort` and `IsNumeric` across all
    clades (`isShort_and_isNumeric_of_mem_support_numericOffspringPMF`), induces the exact same
    generation distribution as `offspringPMF` (`map_generation_numericOffspringPMF_eq`), and
    satisfies the Section 6 integer lower bound across all clades
    (`poisson_uniform_numericOffspring_int_prob_ge`).

### 2. Finite Clade Size $n$ vs. Infinite-Population Generation Evolution in Section 4.3 (Theorem 2, lines 484–525)

- **Source statement**: Theorem 2 (`paper.tex`, lines 484–496) states that under the clade process
  of Algorithm 1 (which evolves clades of finite population size $n$) with inverse-prevalence
  weighting $w_k = f_k / g_k$ on $\{k : g_k > 0\}$ and $f_k = \alpha^k$ for $\alpha \in (0, 1)$,
  the long-term generation distribution of the clades has the surreal distribution PMF
  $\mathrm{Su}(\lambda, \alpha)$: $e^{-\lambda}$ at $k = 0$ and
  $e^{-\lambda \alpha^k} - e^{-\lambda \alpha^{k-1}}$ for $k \ge 1$.
- **Discrepancy for fixed finite $n$**: As noted qualitatively in Section 5.1 (`paper.tex`, lines
  582–604, *"When $n$ is small, we simply cannot observe the larger, tail cases... In principle, we
  should therefore work with an infinite population size"*), a finite clade $\mathcal{C}$ of size
  $n$ supports at most $n$ active generations ($g_k > 0$) at any step, and the map
  $Z_k \mapsto e^{\lambda(Z_k - 1)}$ is nonlinear. In particular, when $n = 1$, any clade $[x]$ has
  empirical generation law $\delta_{g(x)}$, so $w_k = \alpha^k / g_k$ normalizes all parent weight
  onto $K = g(x)$ regardless of $\alpha$; the clade generation evolves as the Markov chain on
  $\mathbb{N}$ resetting to $0$ with probability $e^{-\lambda}$ and advancing $K \mapsto K + 1$
  with probability $1 - e^{-\lambda}$, whose unique stationary law is
  $\mathrm{Geom}(e^{-\lambda})$ ($k \mapsto e^{-\lambda}(1 - e^{-\lambda})^k$), independent of
  $\alpha$ and unequal to $\mathrm{Su}(\lambda, \alpha)$ (for example at $\lambda = 2, \alpha = 1/2$,
  where $e^{-2}(1 - e^{-2}) \ne e^{-1} - e^{-2}$).
- **Compiling counterexamples**:
  - `Papers.arxiv_2504_07152.map_generation_cladeStepPMF_one_eq_singleCladeGenStep`,
    `Papers.arxiv_2504_07152.singleCladeGenStep_stationary_iff`,
    `Papers.arxiv_2504_07152.singleCladeGenStep_stationary_one_ne_surrealPMF`, and
    `Papers.arxiv_2504_07152.singleCladeStationaryPMF_ne_surrealPMF` (`SurrealDistribution.lean`).
- **Formalized resolution**: Theorem 2 holds unconditionally for the infinite-population
  (ensemble-law) generation operator `surrealGenStep` induced by Theorem 1: in
  `SurrealDistribution.lean`, we prove one-step absorption from any full-support generation PMF
  (`surrealGenStep_of_forall_mem_support`), reachability of $\{0, \dots, t - 1\}$ and two-step
  parity breaking from arbitrary initial distributions (`mem_support_iterate_surrealGenStep`,
  `parity_breaking_surrealGenStep`), global pointwise CDF and PMF convergence from every initial
  generation distribution $g_0$ including `initialClade g0Max`
  (`tendsto_pmfCDF_iterate_surrealGenStep`, `tendsto_toReal_iterate_surrealGenStep`), and uniqueness
  of `surrealPMF` as the stationary fixed point (`surrealGenStep_fixedPoint_iff`).

## Source & Attribution

- **Title**: *Evolutionary Generation of Random Surreal Numbers for Benchmarking*
- **Author(s)**: Matthew Roughan
- **Copyright**: Copyright © 2025 Matthew Roughan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07152 (`arXiv:2504.07152v1`); DOI: https://doi.org/10.1145/3712255.3726584; Genetic and Evolutionary Computation Conference (GECCO '25), July 14--18, 2025, Malaga
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered sections**: All mathematical definitions, constructions, algorithms, remarks, lemmas,
  theorems, and analytic bounds in Sections 2, 3, 4, and 6 of `arXiv:2504.07152v1`, together with
  canonical dyadic short surreal foundations in `PaperLib.SetTheory.Game.Dyadic`.
- **Empirical plots**: Section 5 reports empirical *in silico* Monte Carlo convergence curves and
  node-count scatter plots (Figures 2–7) without mathematical theorem statements; the benchmark
  parameter regime (`g0Max = 1, n = 4000, λ = 3.5, α = 0.8`) is instantiated and verified jointly
  in `Papers.arxiv_2504_07152.benchmarkRegime_nonvacuous`.
- **Statement discrepancies**: Two subtle interactions in `arXiv:2504.07152v1` (interior splitting
  across equal-valued i.i.d. parent draws in Algorithm 1, and finite clade size `n` versus the
  infinite-population generation operator in Section 4.3) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `PaperLib.SetTheory.Game.Dyadic` | Shared prerequisite | Canonical integer and dyadic Dalí pre-game trees (`Int.toPGame`, `Dyadic.toPGame`), closed-form birthdays, `2 ^ b` level counts, additive order embedding `Dyadic ↪o Surreal`, and short numeric representation (`SetTheory.PGame.IsShort.toDyadic`). |
| `Papers.arxiv_2504_07152.Defs` | Section 2 | Left, right, and combined parent sets (`leftParents`, `rightParents`, `parents`), Keddie's hereditary form identity (`FormIdentical`) vs. `SetTheory.PGame.Equiv`, finite `generation`, unique parentless/generation-`0` sink characterization, `dali`, and Figure 1 (`figOneForm`). |
| `Papers.arxiv_2504_07152.Splitting` | Section 3 | Initial canonical clade (`initialClade`), `(· ≤ ·)` parent sorting (`sortParentVec`), literal ordered splitting (`splitForm`), and tie-safe numeric splitting (`numericSplitForm`). |
| `Papers.arxiv_2504_07152.Synthesis` | Section 3 | `Poisson(λ)` parent counts (`poissonParentPMF`), `U(0, n_p)` and `Bin(n_p, 1 / 2)` split laws (`uniformSplitPMF`, `binomialSplitPMF`), weighted parent selection (`parentDrawPMF`), i.i.d. sampling (`iidVecPMF`), and offspring/clade Markov kernels (`offspringPMF`, `numericOffspringPMF`, `cladeStepPMF`, `numericCladeStepPMF`). |
| `Papers.arxiv_2504_07152.GenerationStep` | Sections 4.1–4.2 | Discrete CDFs (`pmfCDF`), generation-`0` probability and expected clade proportion `e ^ (-λ)` (Lemma 1), weighted parent PMF `weightedGenPMF`, conditional `Z_k ^ n_p` maximum-parent law, and post-clade CDF `G'_{k + 1} = e ^ (λ (Z_k - 1))` (Theorem 1). |
| `Papers.arxiv_2504_07152.SplittingIntegers` | Section 6 | Conway dyadic value (`surrealValue`), parent-value sandwiching and minimal-generation simplicity, Simon's Extra Option Theorem (Theorem 3), minimal-magnitude integer value of one-sided short surreals (Theorem 4), `(2 / λ)(1 - e ^ (-λ)) - e ^ (-λ)` integer lower bound, and strict Binomial `<` Uniform extreme-split comparison. |
| `Papers.arxiv_2504_07152.SurrealDistribution` | Section 4.3 & §5–6 | Inverse-prevalence weights (`invPrevalenceWeight`), the surreal distribution `Su(λ, α)` (`surrealPMF`), population generation step (`surrealGenStep`), stationarity, reachability, aperiodicity, and global convergence (Theorem 2), `n = 1` finite-clade counterexample (`singleCladeGenStep`), geometric tail asymptotic, and `benchmarkRegime_nonvacuous`. |
