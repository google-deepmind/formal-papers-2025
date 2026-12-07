# On the Maximization of Real Sequences (`arXiv:2506.18409v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Maximization of Real Sequences*
- **Author(s)**: Assalé Adjé
- **Copyright**: Copyright © 2026 Assalé Adjé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18409 (`arXiv:2506.18409v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`, compiled source `sequenceresultsjdea_corrected_arxiv.tex`). All definitions, lemmas, propositions, theorems, corollaries, termination-verified maximization algorithms, sequence applications (factorial ratios, logistic maps, Fibonacci consecutive-term ratios, and the accelerated Syracuse / Collatz conjecture equivalence), discrete-time linear Lyapunov bounds, and numerical benchmark tables are formalized inside `namespace Papers.arxiv_2506_18409` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Subsection 4.4, the equivalence between the Collatz conjecture for all integers $N \ge 3$ and the existence of affine upper bounds $\omega_n \le a b^n + c$ with $(a, b, c) \in \mathbb{R}_+ \times (0, 1) \times (2, 3]$ is proved unconditionally in both directions (`collatzConjecture_iff_exists_affine_bound` and `collatzConjecture_iff_exists_affine_bound_nonneg`), using the canonical definition `Nat.CollatzConjecture` from `PaperLib.NumberTheory.Collatz.Basic`.

Minor statement and formula discrepancies identified in the compiled `arXiv:2506.18409v2` source are documented in `## Formalization Notes` below, with compiling standard-Lean-axioms counterexample witnesses on genuine mathematical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean) and amended statements in the main development modules.

## Formalization Notes

The notes below record statement and formula discrepancies identified in the compiled LaTeX source of Assalé Adjé, *On the Maximization of Real Sequences* (`arXiv:2506.18409v2`, `sequenceresultsjdea_corrected_arxiv.tex`), together with the corresponding Lean 4 counterexample witnesses in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean) and amended statements in the main development modules.

---

### 1. Zero Degeneracy in Example `faussexam` and Proposition `nonemptyfun` (1)

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 449–462 and lines 514–525.
- **Note**: For $u \in \mathbb{R}^\mathbb{N}$ with $\mathfrak{s}(u) \in \mathbb{R}_+^* \cup \{+\infty\}$ (and arbitrary $u \in \mathbb{R}^\mathbb{N}$ in the proof of Proposition `nonemptyfun` (1)), the source defines
  $$h_k(x) = \left(\frac{|u_k| + 1}{|u_k| + 0.5}\right)^k |u_k| x$$
  and states that $h_k \in \Omega([0, 1])$ for every $k \in \mathbb{N}$. Whenever an individual term satisfies $u_k = 0$ (for example, $u_0 = 0$ while $u_1 = 1$, which still satisfies $\mathfrak{s}(u) = 1 \in \mathbb{R}_+^*$), the factor $|u_k|$ vanishes, so $h_k$ is identically $0$ on $[0, 1]$ and fails to be strictly increasing.
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_faussexam_zero_not_strictMono` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Formalized statement**: Replacing $|u_k|$ with $|u_k| + 1$ preserves $u_k \le h_k(\beta_k^k)$ and ensures $h_k \in \Omega([0, 1])$ for all $k \in \mathbb{N}$ (`Papers.arxiv_2506_18409.gammaSet_nonempty` in [`UpperBounds.lean`](Papers/arxiv_2506_18409/UpperBounds.lean)).

### 2. Boundary Condition $\alpha_k(0) = 0$ in Lemma `existence` and Proposition `monfun`

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 606–634.
- **Note**: Lemma `existence` considers a decreasing sequence $\alpha = (\alpha_k)_{k \in \mathbb{N}} \in \Omega([0, 1])^\mathbb{N}$ satisfying $\inf_{k \in \mathbb{N}} \inf_{x \in (0, 1]} \alpha_k(x) / x \ge a$ and $\gamma_k \in (c, \mathfrak{s}(u))$, defines $h_k(x) = \alpha_k(x) + \gamma_k$, and concludes that $(h, \beta)$ is useful by asserting $h_k(0) = \gamma_k < \mathfrak{s}(u)$ at $k = \mathbf{K}_u^s$ (line 625). This equality holds only when $\alpha_k(0) = 0$. Without $\alpha_k(0) = 0$ — and in particular for the explicit choice $\alpha_k(x) = x(k + 1)^{-1} + a$ in Proposition `monfun` (line 633) — one has $h_k(0) = a + \gamma_k > a + c \ge a b^{\mathbf{K}_u^s} + c = \mathfrak{s}(u) \ge u_k$ for all $k \in \mathbb{N}$, so $\mathcal{S}(u, h) = \emptyset$ and $h$ is never useful.
- **Counterexample witnesses**: `Papers.arxiv_2506_18409.erratum_existence_counterexample` and `Papers.arxiv_2506_18409.erratum_prop_monfun_never_useful` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2506_18409.useful_zeroDec_of_affine` and `Papers.arxiv_2506_18409.exists_nonconstant_useful_zeroDec` in [`UpperBounds.lean`](Papers/arxiv_2506_18409/UpperBounds.lean) include $\alpha_k(0) = 0$ (using $\alpha_k(x) = x(k + 1)^{-1} + a x$).

### 3. Nested Maximum Update in Algorithm `algomaingen`

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 898–929.
- **Note**: In the second `while` loop (`k <= K`), the update `if vmax < u_k` is nested inside `if k in S(u, h)`. When the maximizers of $u$ lie outside $\mathcal{S}(u, h)$ (i.e., $u_{k^*} \le h_{k^*}(0)$ at $k^* \in \operatorname{Argmax}(u)$, while another index $k' \ge \mathfrak{m}(h, \beta)$ satisfies $u_{k'} > h_{k'}(0)$), the algorithm skips $k^*$ and outputs a strictly suboptimal value and index.
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_algorithms_skip_argmax` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Amended algorithms**: Performing the maximum update `if vmax < u_k` unconditionally at each visited index $k$ (and updating $K$ whenever $k \in \mathcal{S}(u, h)$) guarantees termination with $\mathfrak{s}(u)$ and $\mathbf{K}_u = \min \operatorname{Argmax}(u)$ (`Papers.arxiv_2506_18409.algEvDecRun`, `algEvDecRun_correct`, and its $\mathfrak{m}(h, \beta) = 0$ specialization `algZeroDecRun`, `algZeroDecRun_correct` in [`UpperBoundProperties.lean`](Papers/arxiv_2506_18409/UpperBoundProperties.lean)).

### 4. Factorial Denominator in Subsection 4.1 Constant Upper Bound Display

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 1014–1017.
- **Note**: For $x_n = a^n / n!$, $g(t) = t(a + 1)^a$, and $\beta = a / (a + 1)$, the display for $\mathfrak{F}_x(n, \{g\}, \{\beta\})$ prints $a!$ in place of $n!$ inside the logarithm ($\ln(a^n / (a!(a + 1)^a))$ instead of $\ln(a^n / (n!(a + 1)^a))$), which differs from the exact value whenever $n \ne a$ (for instance at $a = 2, n = 0$). Evaluating at $n = a$ (lines 1020–1021) yields the intended expression with $a!$.
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_simpleRatio_constG_factorial` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Formalized statements**: `Papers.arxiv_2506_18409.simpleRatio_constG_fuFunReal` and `Papers.arxiv_2506_18409.simpleRatio_constG_fuFunReal_at_a` in [`Applications/Sequences.lean`](Papers/arxiv_2506_18409/Applications/Sequences.lean).

### 5. Usefulness at $k = 0$ of $h(x) = r/4 + x$ for Logistic Sequences

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, line 1033.
- **Note**: For $y_{n+1} = r y_n (1 - y_n)$ with $r \in (0, 4]$ and $y_0 \in (0, 1)$, the text remarks that $h(x) = r/4 + x$ is not useful because $y_n \le h(0) = r/4$ for all $n \in \mathbb{N}$. While $y_n \le r/4$ holds for every $n \ge 1$, the initial value $y_0 \in (0, 1)$ may exceed $r/4$ (for example, $r = 2$ and $y_0 = 3/4$), in which case $0 \in \mathcal{S}(y, h)$ and $h$ is useful.
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_logistic_useful_at_zero` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Amended characterization**: `Papers.arxiv_2506_18409.logisticSeq_const_affine_isUseful_iff` in [`Applications/Sequences.lean`](Papers/arxiv_2506_18409/Applications/Sequences.lean) proves that $h(x) = r/4 + x$ is useful if and only if $r / 4 < y_0$.

### 6. Singularity at $x = 1$ When $u_0 = 0$ in Subsection 4.3 Fibonacci Ratio Upper Bound

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 1049–1057.
- **Note**: When $u_0 = 0$ and $u_1 > 0$, one has $A + B = u_0 = 0$, so the denominator $A x^{-1} + B$ in $h(x) = \phi\bigl(1 - \frac{B\phi^{-2} + B}{A x^{-1} + B}\bigr)$ vanishes at $x = 1$ and $h(x) \to +\infty$ as $x \to 1^-$, preventing continuous extension to $[0, 1]$. Truncating and extending $h$ linearly on $[\phi^{-4}, 1]$ yields a continuous strictly increasing function on $[0, 1]$ matching the original formula at $\beta^n = \phi^{-2n}$ for all $n \ge 2$.
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_fibonacci_u0_zero_pole` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Amended statements**: `Papers.arxiv_2506_18409.fibRatioRepairedH` and `Papers.arxiv_2506_18409.fibRatioSeq_max_and_ksNat_of_zero` in [`Applications/Sequences.lean`](Papers/arxiv_2506_18409/Applications/Sequences.lean).

### 7. Residual Set $\mathcal{S}(\nu, h_P) = \mathbb{N}$ for Nilpotent Stable Matrices in Subsection 4.5.1

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, line 1113.
- **Note**: Line 1113 states that the terms $\nu_k = \|A^k\|_2^2$ are strictly positive for all $k \in \mathbb{N}$ and hence $\mathcal{S}(\nu, h_P) = \mathbb{N}$. For a stable nilpotent matrix such as $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ with $P = \operatorname{Diag}(1, 2) \in \mathcal{L}_A$, one has $A^2 = 0$, so $\nu_2 = 0 = h_P(0)$ and $2 \notin \mathcal{S}(\nu, h_P)$. In general, $\mathcal{S}(\nu, h_P) = \{k \in \mathbb{N} : A^k \ne 0\}$ (which always contains $0$ and $\mathbf{K}_\nu^s$).
- **Counterexample witness**: `Papers.arxiv_2506_18409.erratum_lyapunov_resSet_nilpotent` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Formalized statements**: `Papers.arxiv_2506_18409.l2_opNorm_sq_pow_le_lyapunov` and `Papers.arxiv_2506_18409.lyapunov_gammaZeroCst` in [`Applications/LinearSystems.lean`](Papers/arxiv_2506_18409/Applications/LinearSystems.lean).

### 8. Table `smallbenchs` Entries at $\lambda = 0.1$ and $\lambda = 0.25$ in Subsection 4.5.2

- **Source location**: `sequenceresultsjdea_corrected_arxiv.tex`, lines 1162–1188.
- **Note**: For $A_\lambda = \lambda I_d + U$ ($d \ge 2$) and $\nu_k = \|A_\lambda^k\|_2^2$, Table `smallbenchs` lists $\mathbf{K}_\nu^s = 0$, $\max_{k \in \mathbb{N}} \nu_k = 1$, and $\mathfrak{F}_\nu(\mathbf{K}_\nu^s) = 1$ at $\lambda = 0.1$ and $\lambda = 0.25$. Evaluating $A_\lambda$ on the last standard basis vector $e_d$ gives $\|A_\lambda e_d\|_2^2 = 1 + \lambda^2 > 1 = \|I_d\|_2^2 = \nu_0$ for every $\lambda \ne 0$, while $\|A_\lambda^k\|_2^2 < 1$ for all $k \ge 2$ whenever $|\lambda| \le 1/4$. Thus the unique maximizer occurs at $k = 1$, giving $\mathbf{K}_\nu^s = 1$, $\max_{k \in \mathbb{N}} \nu_k = \lambda^2 + \frac{1}{2} + \frac{1}{2}\sqrt{4\lambda^2 + 1} > 1$, and $\lfloor \mathfrak{F}_\nu(1, h_{P_q}, \beta_{P_q}) \rfloor = 1$.
- **Counterexample witnesses**: `Papers.arxiv_2506_18409.erratum_linear_table_small_lambda` and `Papers.arxiv_2506_18409.erratum_linear_table_small_lambda_any_dim` in [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean).
- **Exact benchmark evaluations**: `Papers.arxiv_2506_18409.linearExample_benchmark_one_tenth` and `Papers.arxiv_2506_18409.linearExample_benchmark_one_fourth` in [`Applications/LinearBenchmarks.lean`](Papers/arxiv_2506_18409/Applications/LinearBenchmarks.lean).

## Module Architecture

- [`../arxiv-2506.18409.lean`](Papers/arxiv_2506_18409/) — top-level module re-exporting the entire formalization.
- [`Preliminaries.lean`](Papers/arxiv_2506_18409/Preliminaries.lean) — Section 2.1: sequence supremum (`seqSup`, `seqSupReal`), limit superior (`seqLimsup`), bounded-above sequence set `LambdaSet`, `argmaxSet`, prefix-dominates-tail sets (`deltaSet`, `deltaStrictSet`) and their infima (`kInf`, `ksInf`, `kNat`, `ksNat`), and limit-superior comparison sets (`rSet`, `rStrictSet`).
- [`OmegaUnit.lean`](Papers/arxiv_2506_18409/OmegaUnit.lean) — Sections 2.2 and 3.3.1: the lattice `OmegaUnit` ($\Omega([0, 1])$) of strictly increasing continuous functions on $[0, 1]$, unit-interval inverses (`OmegaUnit.invFun`), range intersections (`imfSet`, `imfPair`), finite-family extrema (`infFamily`, `supFamily`), and the inverse comparison lemma (`invcompare`).
- [`UpperBounds.lean`](Papers/arxiv_2506_18409/UpperBounds.lean) — Subsections 2.2, 3.1, 3.2, and 3.3.1: upper bound sequence classes (`gammaSet`, `gammaEvCst`, `gammaZeroCst`, `gammaFEvDec`, `gammaEvDec`, `gammaFZeroDec`, `gammaZeroDec`), usefulness predicates (`resSet`, `IsUseful`, `IsUsefullyDec`), the upper bound functional `fuFun`, existence of optimal affine and non-constant decreasing upper bounds, and lattice/order monotonicity of `fuFun`.
- [`UpperBoundProperties.lean`](Papers/arxiv_2506_18409/UpperBoundProperties.lean) — Subsections 3.1, 3.3.2, and 3.4: structural, hitting-time (`prop:simpleFuprop`), tail-domination, and antitonicity properties (`mainprop`) of `fuFun`, upper bounds on `ksNat u`, formula optimality, the finite-prefix maximization theorem, and verified algorithms (`algEvDecRun`, `algZeroDecRun`, `algCstRun`, and their `Max` variants returning `ksNat u`).
- [`Applications/Sequences.lean`](Papers/arxiv_2506_18409/Applications/Sequences.lean) — Subsections 4.1–4.4: maximization and gap analysis for $x_n = a^n / n!$, logistic sequences $y_{n+1} = r y_n (1 - y_n)$, Fibonacci consecutive-term ratios $z_n = u_{n+1} / u_n$, and the equivalence between the Collatz conjecture for $N \ge 3$ and exponential-affine upper bounds with $c \in (2, 3]$ on accelerated Syracuse orbits.
- [`Applications/LinearSystems.lean`](Papers/arxiv_2506_18409/Applications/LinearSystems.lean) — Subsections 4.5.1 and 4.5.3: discrete-time Lyapunov solutions `IsDiscreteLyapunovSol`, weighted norms `posDefVecNorm` and `posDefOpNorm`, Rayleigh quotient sandwiches, exponential bounds on $\|A^k\|_2^2$, and non-constant decreasing Lyapunov sequences.
- [`Applications/LinearExample.lean`](Papers/arxiv_2506_18409/Applications/LinearExample.lean) — Subsections 4.5.2 and 4.5.3: closed-form powers and Euclidean operator norms of the $d \times d$ Jordan-corner matrix $A_\lambda = \lambda I_d + U$, exact Lyapunov cone characterization and weighted operator norm for $P_q = \operatorname{Diag}(1, \dots, 1, q)$, closed-form `fuFunReal`, and a concrete non-constant decreasing Lyapunov sequence witness.
- [`Applications/LinearBenchmarks.lean`](Papers/arxiv_2506_18409/Applications/LinearBenchmarks.lean) — Subsection 4.5.2: exact verification of $\mathbf{K}_\nu^s$ and $\lfloor \mathfrak{F}_\nu(\mathbf{K}_\nu^s, h_{P_q}, \beta_{P_q}) \rfloor$ across all eight rows of Table `smallbenchs` ($\lambda \in \{0.1, 0.25, 0.5, 0.75, 0.9, 0.99, 0.999, 0.99995\}$) in every dimension $d \ge 2$.
- [`ErrataWitnesses.lean`](Papers/arxiv_2506_18409/ErrataWitnesses.lean) — compiling standard-Lean-axioms counterexamples on genuine carriers for the source discrepancies cataloged in `## Formalization Notes`.
