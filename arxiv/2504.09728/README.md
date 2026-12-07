# Sleeping Beauty and Markov chains (`arXiv:2504.09728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sleeping Beauty and Markov chains*
- **Author(s)**: Dawid Tarłowski
- **Copyright**: Copyright © 2025 Dawid Tarłowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09728 (`arXiv:2504.09728v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, theorems, and exercises in the compiled text of Dawid Tarłowski's *Sleeping Beauty and Markov chains* (`arXiv:2504.09728`, `Sleeping.Tarlowski.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coin-toss probability space vs. awakening state space**: models the infinite sequence of independent fair coin tosses $\omega \in \{H, T\}^{\mathbb{N}}$ via `Measure.infinitePi` (`fairCoinProductMeasure`, where each toss has Heads probability $1/2$) and constructs the deterministic awakening sequence $\mathbb{X} = (X_1, X_2, \dots)$ on the three-state space $X = \{M_H, M_T, Tu\}$ (`SBState`).
- **Markov property and path law**: proves via finite prefix cylinder masses that $\mathbb{X}$ is a homogeneous Markov chain with initial distribution $\mathbb{P}_{X_1} = [1/2, 1/2, 0]$ (`sbInitDist`) and transition matrix $P$ (`sbTransitionMatrix`), establishing one-step and $n$-step transition conditioning identities and $\mathbb{P}_{X_n} = \mathbb{P}_{X_1} P^{n-1}$.
- **Finite ergodic Markov chains (`MC-LLN`)**: establishes return-length GCD class invariance across communicating states, one-step positive-diagonal aperiodicity, existence and uniqueness of the stationary probability distribution $\pi P = \pi$ for finite ergodic stochastic matrices, asymptotic marginal convergence $P_1 P^n \to \pi$ (Theorem 1), and the Markov-chain strong law of large numbers (Theorem 2, `MC-LLN`).
- **Stationary distribution $\pi = [1/3, 1/3, 1/3]$ and exact marginals**: proves that $P$ is irreducible, aperiodic, and ergodic with unique stationary distribution $\pi = [1/3, 1/3, 1/3]$, deduces both $\mathbb{P}[X_t = M_H] \to 1/3$ and $\frac{1}{n}\sum_{i=1}^n \mathbf{1}_{\{M_H\}}(X_i) \to 1/3$ $\mathbb{P}$-almost surely, and proves by induction the exact closed-form marginal distribution for every $n \ge 1$.

## Module Map

| Source Section (`Sleeping.Tarlowski.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{Markov}`, lines 190–226): state space $\{M_H, M_T, Tu\}$, fair-coin product space $\{H, T\}^{\mathbb{N}}$, awakening process $\mathbb{X}$ | `Papers.arxiv_2504_09728.SleepingBeautyChain` | `SBState`, `sbStateEquivFinThree`, `fairCoinPMF`, `fairCoinMeasure`, `fairCoinProductMeasure`, `iIndepFun_coinFlip`, `sbProcess`, `sbProcess1`, `sbProcess_of_heads_tails` |
| Section 2 (`\label{Markov}`, lines 239–266): initial distribution $[1/2, 1/2, 0]$, transition matrix $P$ (`\eqref{M}`), path law | `Papers.arxiv_2504_09728.SleepingBeautyChain` | `sbInitDist`, `sbInitMeasure`, `sbTransitionMatrix`, `sbKernel`, `hasLaw_sbProcess` |
| Section 2 (`\label{Markov}`, lines 268–300): irreducibility, aperiodicity, return-length GCD invariance, ergodicity, Theorem 1, Theorem 2 (`MC-LLN`) | `Papers.arxiv_2504_09728.FiniteErgodic` | `returnPeriod`, `returnPeriod_eq_of_isIrreducible`, `isAperiodic_of_isIrreducible_of_pos_diag`, `IsErgodic`, `IsErgodic.existsUnique_stationary`, `tendsto_vecMul_pow_of_isAperiodic`, `tendsto_prob_eq_of_isAperiodic`, `ae_tendsto_cesaro_succ_of_isIrreducible` |
| Section 2 (`\label{Markov}`, lines 228–325): Markov property, $n$-step transitions, ergodicity of $P$, $\pi = [1/3, 1/3, 1/3]$ (`\eqref{Pi}`), `MC-LLN` frequency $1/3$, closed-form marginal exercise | `Papers.arxiv_2504_09728.MarkovAndErgodicAnalysis` | `cond_sbProcess_history_eq`, `cond_sbProcess_eq_sbTransitionMatrix`, `cond_sbProcess_nstep_eq`, `sbProcess1_dist_eq_vecMul_pow`, `isIrreducible_sbTransitionMatrix`, `isAperiodic_sbTransitionMatrix`, `isErgodic_sbTransitionMatrix`, `sbStationaryDist`, `unique_stationary_sbTransitionMatrix`, `tendsto_sbProcess1_prob_mh_eq_third`, `ae_tendsto_sbProcess1_heads_freq`, `sbProcess1_prob_eq_closed_form` |
| Top-level export | `Papers.arxiv_2504_09728` | Re-exports `FiniteErgodic`, `SleepingBeautyChain`, and `MarkovAndErgodicAnalysis` |
