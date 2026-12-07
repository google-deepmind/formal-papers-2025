# Formalization of *Parallel KKT Solver in PIQP for Multistage Optimization* (`arXiv:2511.00946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the LaTeX source (`ifacconf.tex`, source lines 1–1130) of *Parallel KKT Solver in PIQP for Multistage Optimization* (`arXiv:2511.00946`, version `v1`). Each discrepancy is backed by both a machine-checked counterexample theorem and the amended theorem in `Papers.arxiv_2511_00946`.

---

### 1. Algorithm 2 (Section 3.2, `ifacconf.tex` source lines 494–514): Omitted Stage-Update Threading, Overwritten Global Accumulator, and Discarded Separator-to-Global Couplings

- **Source location**: `arXiv:2511.00946v1`, Section 3.2, Algorithm 2 (`ifacconf.tex` source lines 494–514).
- **Note**:
  1. **Source line 497**: $\Delta \hat{y}_{ik} \gets \hat{D}_{ik}^{-1} \hat{r}_{ik}$ always reads the unmodified input $\hat{r}_{ik}$ rather than the stage-coupled right-hand side $\Delta \hat{y}_{i+1,k} \gets \hat{r}_{i+1,k} - \hat{E}_{ik} \Delta \hat{y}_{ik}$ computed on source line 498 of iteration $i$.
  2. **Source line 500**: $\Delta \hat{y}_{g,k} \gets -\hat{G}_{ik} \Delta \hat{y}_{ik}$ uses assignment (`=`) rather than accumulation (`+=`), overwriting stages $1, \dots, N_k - 1$ instead of computing $-\sum_{i=1}^{N_k} \hat{G}_{ik} \Delta \hat{y}_{ik}$ (Eq. (9c)).
  3. **Source line 513**: $\Delta \hat{y}_g \gets \hat{r}_g + \sum_{k=1}^p \Delta \hat{y}_{g,k}$ overwrites $\Delta \hat{y}_g$ after source line 511 updated $\Delta \hat{y}_g \gets \Delta \hat{y}_g - \hat{Q}_k \Delta \hat{y}_k$ inside the sequential loop (source lines 507–512), discarding the $-\sum_{k=2}^p \hat{Q}_k \Delta \hat{y}_k$ terms.
- **Lean counterexample**: `Papers.arxiv_2511_00946.printedAlg2Forward_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_00946/ErrataCounterexamples.lean) proves on `coupledWitnessQP 3` / `witnessPartition3` that $\hat{L} \Delta \hat{y}_{\mathrm{printed}} \ne \mathbf{1}$ for $\hat{r} = \mathbf{1}$.
- **Amended formalization**: `Papers.arxiv_2511_00946.alg2Forward` and `Papers.arxiv_2511_00946.lHat_mulVec_alg2Forward` in [`TriangularSolve.lean`](Papers/arxiv_2511_00946/TriangularSolve.lean) thread the subdiagonal updates across $i = 1, \dots, N_k$, accumulate $-\sum_{i=1}^{N_k} \hat{G}_{ik} \Delta \hat{y}_{ik}$, and combine $\hat{r}_g + \sum_{k=1}^p \Delta \tilde{y}_{g,k} - \sum_{k=2}^p \hat{Q}_k \Delta \hat{y}_k$, proving $\hat{L} \Delta \hat{y} = \hat{r}$ for every SPD `BlockTridiagArrowKKT`.

---

### 2. Algorithm 3 (Section 3.2, `ifacconf.tex` source lines 525–541): Overwritten Stage Right-Hand Side and Sign Flip on Source Line 540

- **Source location**: `arXiv:2511.00946v1`, Section 3.2, Algorithm 3 (`ifacconf.tex` source lines 534–541).
- **Note**: Source line 540 sets $\Delta \hat{x}_{i-1,k} \gets \hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$ (for $i > 1$) instead of subtracting $\hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$ from $\Delta \hat{y}_{i-1,k}$. This both erases $\Delta \hat{y}_{i-1,k}$ and reverses the sign of the superdiagonal coupling $\hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$.
- **Lean counterexample**: `Papers.arxiv_2511_00946.printedAlg3Backward_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2511_00946/ErrataCounterexamples.lean) proves on `coupledWitnessQP 3` / `witnessPartition3` that $\hat{L}^\top \Delta \hat{x}_{\mathrm{printed}} \ne \Delta \hat{y}$ for the unit basis vector $\Delta \hat{y} = e_{(\mathrm{seg}\,0\,0,\,0)}$.
- **Amended formalization**: `Papers.arxiv_2511_00946.alg3Backward` and `Papers.arxiv_2511_00946.lHat_transpose_mulVec_alg3Backward` in [`TriangularSolve.lean`](Papers/arxiv_2511_00946/TriangularSolve.lean) subtract $\hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$ from $\Delta \tilde{x}_{i-1,k}$, proving $\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$ for every SPD `BlockTridiagArrowKKT`.

---

### 3. Continuous Optimal Segment Length Denominator (Section 3.3, `ifacconf.tex` source line 771)

- **Source location**: `arXiv:2511.00946v1`, Section 3.3 (`ifacconf.tex` source line 771).
- **Note**: Source line 771 states $\bar{N}_k^* \coloneqq (N - p + 1) / (p + \sigma)$ with $\sigma = 19/7$. Substituting the workload-balance relation $N_1 = \sigma N_k$ (source line 770) into the horizon partition constraint $N_1 + (p - 1) N_k + (p - 1) = N$ (Eq. (13), source line 777) yields $(p - 1 + \sigma) N_k = N - p + 1$, so the exact continuous solution is
  $$\bar{N}_k^* = \frac{N - p + 1}{p - 1 + \sigma}.$$
- **Lean counterexample**: `Papers.arxiv_2511_00946.printedIdealSegLen_counterexample` in [`FlopAnalysis.lean`](Papers/arxiv_2511_00946/FlopAnalysis.lean) proves that at $N = 43, p = 4$, the printed expression $(N - p + 1)/(p + \sigma) = 280/47 \in (5, 6)$ causes both floor ($\lfloor 280/47 \rfloor = 5$) and ceiling ($\lceil 280/47 \rceil = 6$) to miss the unique integer optimum $(N_1^*, N_k^*) = (19, 7)$ of Eq. (13) (whereas $(N - p + 1)/(p - 1 + \sigma) = 280/40 = 7$ recovers $(N_1^*, N_k^*) = (19, 7)$ directly).
- **Amended formalization**: `Papers.arxiv_2511_00946.idealOtherSegLen`, `Papers.arxiv_2511_00946.optPartition_isFeasible`, and `Papers.arxiv_2511_00946.optPartition_global_min` in [`FlopAnalysis.lean`](Papers/arxiv_2511_00946/FlopAnalysis.lean) prove that rounding $(N - p + 1)/(p - 1 + \sigma)$ yields a feasible integer partition achieving the global minimum of $\max\{\frac{7}{3}N_1, \frac{19}{3}N_k\}$.

---

### 4. Table 2 Minimal Horizon $N_{\gamma=2}$ for $p = 14$ and $p = 16$ (Section 3.3, `ifacconf.tex` source line 813)

- **Source location**: `arXiv:2511.00946v1`, Section 3.3, Table 2 (`ifacconf.tex` source line 813).
- **Note**: Table 2 reports $N_{\gamma=2} = 52$ for $p = 14$ and $N_{\gamma=2} = 58$ for $p = 16$. Under the paper's exact factorization complexity definitions $\mathcal{O}_{\mathrm{seq}}(N) = (\frac{7}{3}N - 2)b^3$, $\mathcal{O}_{\mathrm{par}}(N; p) = (\max\{\frac{7}{3}N_1^*, \frac{19}{3}N_k^*\} + \frac{10}{3}p - \frac{19}{3})b^3$, and the feasibility constraint $N_1, N_k \in \mathbb{N}_+$ in Eq. (13):
  - For $p = 14$ and $N = 52$, $N_k = 3$ would require $13 \cdot 3 + 13 + N_1 = 52 + N_1 \ge 53$, so $(N_1^*, N_k^*) = (13, 2)$ and $\gamma(52; 14) = 358/212 = 179/106 \approx 1.689 < 2$; the minimal feasible horizon with $\gamma(N; 14) \ge 2$ is $N_{\gamma=2} = 53$ ($\gamma(53; 14) = 365/178 \approx 2.051 \ge 2$).
  - For $p = 16$, $N_k = 3$ requires $15 \cdot 3 + 15 + N_1 = 60 + N_1 \ge 61$, so $N = 58, 59, 60$ all force $N_k^* = 2$ with $\gamma(58; 16) = 400/232 = 50/29 \approx 1.724 < 2$, $\gamma(59; 16) = 407/239 \approx 1.703 < 2$, and $\gamma(60; 16) = 414/246 = 69/41 \approx 1.683 < 2$; the minimal feasible horizon with $\gamma(N; 16) \ge 2$ is $N_{\gamma=2} = 61$ ($\gamma(61; 16) = 421/198 \approx 2.126 \ge 2$). (Table 2's printed entries $52$ and $58$ correspond to evaluating $N_k = \lceil \bar{N}_k^* \rceil = 3$ without enforcing $N_1 \ge 1$.)
- **Lean counterexample & verification**: `Papers.arxiv_2511_00946.table2_gamma2_p14_p16_erratum` and `Papers.arxiv_2511_00946.table2_thresholds_verified` in [`FlopAnalysis.lean`](Papers/arxiv_2511_00946/FlopAnalysis.lean) verify both the sub-$2\times$ speedups for all feasible partitions at $(p=14, N=52)$ and $(p=16, N=58)$, the exact repaired minima $(N_{\gamma=2}(14) = 53, N_{\gamma=2}(16) = 61)$, and every other threshold entry in Table 2.

## Source & Attribution

- **Title**: *Parallel KKT Solver in PIQP for Multistage Optimization*
- **Author(s)**: Fenglong Song, Roland Schwan, Yuwen Chen, Colin N. Jones
- **Copyright**: Copyright © 2025 Fenglong Song, Roland Schwan, Yuwen Chen, Colin N. Jones (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00946 (`arXiv:2511.00946`, formalized from version `v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical formulations, parallel factorization and triangular-solve algorithms, complexity and optimal partitioning theorems, and race-line multistage QP application in `arXiv:2511.00946v1` (`ifacconf.tex`, source lines 1–1130 ending at `\end{document}`).

- **Axioms**: Every theorem in `Papers.arxiv_2511_00946` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** custom axioms, **zero** external megatheorems, and **zero** `sorry`s.
- **Canonical Upstream Reuse**:
  - Lower-triangular positive-diagonal Cholesky factorization (`cholLower`) is bridged directly to `PaperLib.Analysis.Matrix.MinimalCholesky` (`Matrix.PosSemidef.minimalCholesky`, `minimalCholesky_isPosDiag_of_posDef`, `minimalCholesky_mul_transpose`, `minimalCholesky_eq_of_isMinimal`, `minimalCholesky_eq_tauCeti_cholesky`).
  - Stacked multistage quadratic objectives and feasibility (`objective_eq_qpObj`, `isFeasible_iff_qpFeasible`) are bridged directly to `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram` (`Optimization.qpObj`, `Optimization.IsQPFeasible`).
- **Truthful Scope**: All mathematical definitions, algorithms, correctness theorems, flop complexity formulas, optimal partitioning results (Sections 2, 3.1, 3.2, 3.3), and the closed-spline race-line multistage QP formulation (Section 4.2, Eqs. (14)–(17)) are formalized and proved. Empirical hardware runtime measurements in Section 4.1 (chain-of-masses C++/Eigen3/BLASFEO/OpenMP timings on AMD Ryzen 9 3900X) and Section 4.2.4 (Silverstone $N=2356$ runtime benchmarks in Table 3) are empirical software benchmarks rather than mathematical theorems and are excluded accordingly.

## Section-to-Module Map

| Paper Section (`ifacconf.tex` `v1`) | Lean Module (`Papers/arxiv_2511_00946/`) | Key Formalized Results |
|:--- |:--- |:--- |
| Preliminaries & Section 2 (Eqs. (1)–(2)) | [`Defs.lean`](Papers/arxiv_2511_00946/Defs.lean) | `cholLower` (via `MinimalCholesky`), `posDef_schurComplement_of_fromBlocks`, `MultistageQP`, `BlockPartition`, orthogonal permutation $P$, `BlockTridiagArrowKKT` ($\Psi, \hat{\Psi}$) |
| Section 2 (Eqs. (1)–(3), `ifacconf.tex` source lines 110–257) | [`StageFormulation.lean`](Papers/arxiv_2511_00946/StageFormulation.lean) | `qpHessian`, `objective_eq_qpObj`, `isFeasible_iff_qpFeasible`, block-tridiagonal-arrow sparsity, `piqpKKTMatrix_posDef`, `piqpToBlockTridiagArrowKKT`, `coupledWitnessQP` |
| Section 3.1 (Algorithm 1 steps 1–13, Eqs. (4)–(5), `ifacconf.tex` source lines 259–445) | [`SegmentCholesky.lean`](Papers/arxiv_2511_00946/SegmentCholesky.lean) | Positive definiteness of $\hat{\Gamma}_k$, segment Cholesky blocks $\hat{D}_{ik}, \hat{E}_{ik}$, coupling solves $\hat{\Pi}_k, \hat{B}_{ik}^\top, \hat{F}_k, \hat{G}_{ik}$ |
| Section 3.1 (Algorithm 1 steps 15–21, Eqs. (6)–(8d), `ifacconf.tex` source lines 446–483) | [`ParallelCholesky.lean`](Papers/arxiv_2511_00946/ParallelCholesky.lean) | Sequential Schur complement $\tilde{\Omega}$ (`omegaTilde_posDef`), Cholesky factor $\hat{\Omega}$, full factor $\hat{L}$, exact reconstruction `lHat_mul_transpose` ($\hat{L}\hat{L}^\top = \hat{\Psi}$) and `lHat_eq_cholLower` |
| Section 3.2 (Algorithms 2–3, Eqs. (9a)–(12c), `ifacconf.tex` source lines 487–629) | [`TriangularSolve.lean`](Papers/arxiv_2511_00946/TriangularSolve.lean) | `alg2Forward` (`lHat_mulVec_alg2Forward`), `alg3Backward` (`lHat_transpose_mulVec_alg3Backward`), end-to-end KKT solver `parallelKKTSolve` (`toMatrix_mulVec_parallelKKTSolve`) |
| Section 3.3 (Table 1, Eq. (13), Table 2, `ifacconf.tex` source lines 694–820) | [`FlopAnalysis.lean`](Papers/arxiv_2511_00946/FlopAnalysis.lean) | Table 1 flop counts, optimal balance $\sigma = 19/7$, discrete minimizer `(N_1^*, N_k^*)` (`optPartition_global_min`), asymptotic speedup $\gamma_{\max}$, Table 2 threshold verification (`table2_thresholds_verified`) |
| Section 4.2 (Eqs. (14)–(17), `ifacconf.tex` source lines 962–1083) | [`RaceLineQP.lean`](Papers/arxiv_2511_00946/RaceLineQP.lean) | `RaceTrackData`, cubic spline curvature weights, $C^2$ continuity & closure equivalence with global variable $g \in \mathbb{R}^8$ (`raceLineMultistageQP_isFeasible_iff`), arrow KKT SPD solvability, 3-segment circuit witness |
| Section 3.2 Formalization Notes Verification (`ifacconf.tex` source lines 494–545) | [`ErrataCounterexamples.lean`](Papers/arxiv_2511_00946/ErrataCounterexamples.lean) | Literal printed pseudocode `printedAlg2Forward` and `printedAlg3Backward` with machine-checked counterexamples on `coupledWitnessQP 3` |

## Minor Notation Notes

In addition to the four falsifiable mathematical discrepancies documented in `## Formalization Notes`, the `v1` LaTeX source (`ifacconf.tex`) contains minor index/symbol typographical slips (line numbers below refer to `ifacconf.tex` source lines) that are resolved directly in the definitions:
- Line 190 writes $\bar{h}_i \in \mathbb{R}^{m_i \times n_g}$ while omitting $\bar{F}_i$; lines 114 and 116 fix $\bar{F}_i \in \mathbb{R}^{m_i \times n_g}$ and $\bar{h}_i \in \mathbb{R}^{m_i}$.
- Lines 243–244 display $\Psi_{1,2}^\top, \Psi_{1,2}$ in the off-diagonal tridiagonal illustration where line 250 specifies $\Psi_{i+1,i}$.
- Line 447 writes $\hat{B}_{1,k} \gets B_k$ for $\hat{B}_{1,k}^\top$, line 454 writes $\hat{E}_i^\top$ for $\hat{E}_{ik}^\top$, and line 471 omits the guard $k < p$ on $\hat{H}_k \gets \hat{H}_k \hat{A}_k^{-\top}$.
- Line 571 writes $\Delta x_{N_k k}$ instead of $\Delta \hat{y}_{N_k k}$ in Eq. (9d), and lines 615–624 mix $\Delta \tilde{x}$ and $\Delta y$ in Eqs. (12a)–(12c).
- Line 1017 writes $b_i$ for $b_{yi}$ in the spline coefficient vector $\theta_i$.
