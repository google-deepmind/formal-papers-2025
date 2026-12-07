# Delay-Tolerant Augmented-Consensus-based Distributed Directed Optimization (`arXiv:2510.02889v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algebraic graph and augmented consensus matrix
machinery, convex optimization and machine-learning objective properties, small-gain spectral
analysis, and linear convergence proof from Mohammadreza Doostmohammadian, Narahari Kasagatta
Ramesh, and Alireza Aghasi, *Delay-Tolerant Augmented-Consensus-based Distributed Directed
Optimization* (`arXiv:2510.02889v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of
Mohammadreza Doostmohammadian, Narahari Kasagatta Ramesh, and Alireza Aghasi,
*Delay-Tolerant Augmented-Consensus-based Distributed Directed Optimization*
(`arXiv:2510.02889v1`, `elsarticle-delayopt_rev3_nocolor.tex`),
together with compiling Lean 4 counterexamples in
[`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean), the amended formulations used in the
convergence proof, and the additional explicit hypotheses and metric formulations adopted in the
formalization.

### 1. Gain Matrix `G` Entry `(3, 3)` (Eq. (44))

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, Eq. (44) (`elsarticle-delayopt_rev3_nocolor.tex`, line 547), compared with Eq. (50) (line 607) and Section 4, Eq. (74) (line 865).
- **Note**: Eq. (44) prints the `(3, 3)` entry of the $3 \times 3$ gain matrix $G$ as $\sigma + \alpha c d \varepsilon l y$, whereas the Step-III error bound Eq. (74) (and the characteristic polynomial Eq. (50)) uses $\sigma + \alpha c d \varepsilon l y_-$, where $y = \sup_k \|\mathbf{Y}_k\|_2$ and $y_- = \sup_k \|\mathbf{Y}_k^{-1}\|_2$. Whenever $y < y_-$ (which occurs generically for non-uniform stationary distributions $\pi$ since $\sum_{a} (\mathbf{y}_\infty)_a = n(\overline{\tau}+1)$ or $n$), $\sigma + \alpha c d \varepsilon l y < \sigma + \alpha c d \varepsilon l y_-$, so $G$ with $y$ in `(3, 3)` strictly underestimates the Step-III coefficient.
- **Lean counterexample**: `Papers.arxiv_2510_02889.gainMatrixG_entry22_underestimates_step3` in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean) constructs a $2 \times 2$ irreducible column-stochastic matrix with stationary distribution $(3/4, 1/4)^\top$ (`y = 3/2 < 2 = y_-`) and shows $\sigma + \alpha c d \varepsilon l y < G_{33}$ for every $\alpha, c, d, \varepsilon, l > 0$.
- **Formalized statement**: Use $G_{33} = \sigma + \alpha c d \varepsilon l y_-$ (`gainMatrixG` in [`Papers/arxiv_2510_02889/GainMatrix.lean`](Papers/arxiv_2510_02889/GainMatrix.lean)), matching Eq. (50) and Eq. (74).

### 2. Contraction Factor `η` Missing Step-Size Factor `α`

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, inline definition of $\eta$ (`elsarticle-delayopt_rev3_nocolor.tex`, line 560), compared with Lemma 6 (line 589) and Lemma 9 (line 727).
- **Note**: Line 560 defines $\eta := \max\{1 - n(\overline{\tau}+1)l,\, 1 - n(\overline{\tau}+1)s\}$ without the gradient step size $\alpha$. Without $\alpha$, $\eta$ can be negative (e.g., $\eta = -3$ for $n = 2$, $\overline{\tau} = 1$, $s = l = 1$) and does not match the gradient-descent contraction factor $\eta = 1 - \alpha n(\overline{\tau}+1)s \in (0, 1)$ used in Lemma 6 and Lemma 9 for $0 < \alpha < \frac{1}{n(\overline{\tau}+1)l}$.
- **Lean counterexample**: `Papers.arxiv_2510_02889.unscaledEta_neg_and_stepScaledEta_mem_Ioo` in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean).
- **Formalized statement**: Define $\eta := \max\{|1 - \alpha N_{\mathrm{eff}} l|,\, |1 - \alpha N_{\mathrm{eff}} s|\} = 1 - \alpha N_{\mathrm{eff}} s$ (`perronRoot_gainMatrixG_max_lt_one` in [`Papers/arxiv_2510_02889/GainMatrix.lean`](Papers/arxiv_2510_02889/GainMatrix.lean)).

### 3. Perturbation Vector `s_k` Using Unaugmented `‖x_k‖₂` Instead of `‖x̂_k‖₂`

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, definition of $\mathbf{s}_k$ (Eq. (43), `elsarticle-delayopt_rev3_nocolor.tex`, line 538), compared with Section 4, Eqs. (65), (66), and (74) (lines 810, 815, 852, 859, 866).
- **Note**: Eq. (43) (line 538) defines $\mathbf{s}_k = (\|\mathbf{x}_k\|_2, 0, 0)^\top$ using the current unaugmented vector $\mathbf{x}_k$, whereas Step-II and Step-III bound $\|\overline{\mathbf{x}}_{k-1}\|_2 \le \|\widehat{\mathbf{x}}_{k-1}\|_2$ and require $\|\widehat{\mathbf{x}}_{k-1}\|_2$ in the $(1, 1)$ entry of $\mathbf{s}_{k-1}$. When $\mathbf{x}_{k-1} = 0$ while a delayed block $\mathbf{x}_{k-2} \ne 0$, $\|\mathbf{x}_{k-1}\|_2 = 0 < \|\overline{\mathbf{x}}_{k-1}\|_2$.
- **Lean counterexample**: `Papers.arxiv_2510_02889.unaugmented_norm_lt_augSumAvg_norm` in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean).
- **Formalized statement**: Define $\mathbf{s}_k = (\|\widehat{\mathbf{x}}_k\|_2, 0, 0)^\top$ (`dtacPerturbVec` in [`Papers/arxiv_2510_02889/StepBounds.lean`](Papers/arxiv_2510_02889/StepBounds.lean)).

### 4. Spectral-Radius Delay Exponent in Proof of Lemma 1

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, proof of Lemma 1 (`elsarticle-delayopt_rev3_nocolor.tex`, line 415), compared with Lemma 2 (line 426).
- **Note**: Line 415 writes $\gamma_1 = \gamma^{\overline{\tau}+1}$ after citing $\rho(\overline{C}) \le \rho(C)^{\frac{1}{1+\overline{\tau}}}$ from Lemma 2. For $0 < \gamma < 1$ and $\overline{\tau} \ge 1$, $\gamma^{\overline{\tau}+1} < \gamma^{\frac{1}{1+\overline{\tau}}}$, which reverses the inequality and underestimates the delayed spectral radius bound. (Line 413 also prints the Gelfand spectral-radius exponent as $k$ rather than $1/k$, and Eq. (14) on line 329 prints $\mathbf{y}_{k+1,j}$ for $\mathbf{y}_{k+1,i}$.)
- **Lean counterexample**: `Papers.arxiv_2510_02889.delay_exponent_power_violates_spectral_bound` in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean).
- **Formalized statement**: Use the fractional exponent $\gamma^{\frac{1}{1+\overline{\tau}}}$ (`perronRoot_augMatrix_le_rpow` in [`Papers/arxiv_2510_02889/AugmentedSpectral.lean`](Papers/arxiv_2510_02889/AugmentedSpectral.lean)) and the geometric convergence rate $\gamma_1 \in (0, 1)$ of the deflated augmented matrix (`exists_augConsensusMatrix_pow_sub_le` in [`Papers/arxiv_2510_02889/AugmentedErgodicity.lean`](Papers/arxiv_2510_02889/AugmentedErgodicity.lean)).

### 5. Non-Equivalence of Literal Nodewise Algorithm 1 (Eqs. (12)–(15)) and Augmented Form (Eqs. (17)–(20)), and Lemma 7 (Eq. (53))

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, equivalence claim (`elsarticle-delayopt_rev3_nocolor.tex`, line 355), Eqs. (12)–(15) (lines 326–331), Eqs. (17)–(20) (lines 364–370), and Lemma 7 (Eq. (53), line 684).
- **Note**: Line 355 states that the augmented update Eq. (17) ($\widehat{\mathbf{x}}_{k+1} = \overline{C}_k \widehat{\mathbf{x}}_k - \alpha \widehat{\mathbf{g}}_k$) is equivalent to the nodewise Algorithm 1 update Eq. (12) ($\mathbf{x}_{k+1,i} = \sum_{j,r} C_{k,ij} \mathcal{I}_{k-r,ij}(r) \mathbf{x}_{k-r,j} - \alpha \mathbf{g}_{k,i}$). However, unrolling Eq. (17) subtracts $\alpha \sum_{r=0}^{\overline{\tau}} (\widehat{\mathbf{g}}_{k-r})_{r,i}$ from slot $0$ (including delayed gradient buffer slots), whereas literal Algorithm 1 subtracts only the slot-$0$ local gradient tracker $\alpha \mathbf{g}_{k,i}$, corresponding to $\widehat{\mathbf{x}}_{k+1} = \overline{C}_k \widehat{\mathbf{x}}_k - \alpha (\mathbf{b}^{\overline{\tau}+1}_1 \otimes I_{np}) \mathbf{g}_k$. Consequently, for $\overline{\tau} \ge 1$ and any $\alpha \ne 0$: (i) the two dynamics produce strictly different observed slot-$0$ iterates $\mathbf{x}_{k,i}$ and $\mathbf{z}_{k,i}$ already at $k = 3$; and (ii) literal Lemma 7 Eq. (53) ($\overline{\mathbf{x}}_{k+1} = \overline{\mathbf{x}}_k - \alpha \mathbf{h}_k$) fails for literal Algorithm 1 at $k = 1$ because only the slot-$0$ block of $\widehat{\mathbf{g}}_k$ enters the primal update (contributing effective average step size $\alpha p_0$ where $p_0 = \sum_{i} (\pi_{\overline{C}})_{(0,i)} \in (0, 1]$).
- **Lean counterexample**: `Papers.arxiv_2510_02889.dtacNode_ne_dtacAug_and_lemma7_fails_nodewise` (with standing-assumption witness `erratumUnif_assumptions`) in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean).
- **Formalized statement**: Linear convergence is proved for **both** systems independently under standard Lean axioms: for the full augmented state-space dynamics Eqs. (17)–(20) in [`Papers/arxiv_2510_02889/Convergence.lean`](Papers/arxiv_2510_02889/Convergence.lean) (`dtacAddOpt_linear_convergence`), and for the exact slot-$0$ augmented realization of literal nodewise Algorithm 1 (Eqs. (12)–(15)) in [`Papers/arxiv_2510_02889/NodewiseConvergence.lean`](Papers/arxiv_2510_02889/NodewiseConvergence.lean) (`dtacNodeAugOrbit_projBlock0_eq_nodeStep`, `dtacNodeAddOpt_linear_convergence`), using the exact slot-$0$ stationary mass $p_0 \in (0, 1]$ (`slot0StatMass`).

### 6. Singularity of Full Augmented `Y_k = diag(ŷ_k)` Under Heterogeneous Delays

- **Compiled source location (`arXiv:2510.02889v1`)**: Section 3, definition $\mathbf{Y}_k = \operatorname{diag}(\widehat{\mathbf{y}}_k)$ (`elsarticle-delayopt_rev3_nocolor.tex`, line 312), $y_- := \sup_k \|\mathbf{Y}_k^{-1}\|$ (Eq. (24), line 433), and Section 4, Eq. (65) ($\mathbf{Y}_{k-1}^{-1} \mathbf{Y}_\infty - I_{np(\overline{\tau}+1)}$, lines 807–808), compared with Lemma 8 ($\|\mathbf{Y}_{k-1}^{-1} \mathbf{Y}_\infty - I_{np}\|_2$, Eq. (56), line 712).
- **Note**: With $\widehat{\mathbf{y}}_0 = (\mathbf{1}_n; 0; \dots; 0)$ and heterogeneous delays where some node $i$ has no incoming edge of maximal delay $\overline{\tau}$, the corresponding delayed buffer coordinate $(\overline{\tau}, i)$ has a zero row in $\overline{C}$ and satisfies $(\widehat{\mathbf{y}}_k)_{(\overline{\tau}, i)} = 0$ for every $k \ge 0$ as well as $(\widehat{\mathbf{y}}_\infty)_{(\overline{\tau}, i)} = 0$. Therefore the full $n(\overline{\tau}+1) \times n(\overline{\tau}+1)$ diagonal matrices $\operatorname{diag}(\widehat{\mathbf{y}}_k)$ and $\operatorname{diag}(\widehat{\mathbf{y}}_\infty)$ are singular ($\det = 0$) for all $k \ge 0$ and cannot be inverted on the full augmented state space. By contrast, all slot-$0$ weights $(\widehat{\mathbf{y}}_k)_{(0, i)}$ and $(\widehat{\mathbf{y}}_\infty)_{(0, i)}$ remain strictly positive for every $k \ge 0$, matching the $np$-dimensional identity $I_{np}$ in Lemma 8 (Eq. (56), line 712).
- **Lean counterexample**: `Papers.arxiv_2510_02889.augDiagY_det_eq_zero_of_heterogeneous_delay` in [`Papers/arxiv_2510_02889/Errata.lean`](Papers/arxiv_2510_02889/Errata.lean) exhibits a strongly connected $2$-agent column-stochastic network with heterogeneous delays ($\tau_{01} = 0$, $\tau_{10} = 1$, $\tau_{00} = \tau_{11} = 0$) where $\det(\operatorname{diag}(\widehat{\mathbf{y}}_k)) = 0$ for all $k$ and $\det(\operatorname{diag}(\widehat{\mathbf{y}}_\infty)) = 0$, while $(\widehat{\mathbf{y}}_k)_{(0, i)} > 0$ and $(\widehat{\mathbf{y}}_\infty)_{(0, i)} > 0$ for all $k$ and $i$.
- **Formalized statement**: Restrict the diagonal inverse bounds and Lemma 8 operator-norm estimates to the slot-$0$ block (`exists_dtacAugY_bounds_and_rates` and `exists_diag_dtacAugY_slot0_inv_norm_rates` in [`Papers/arxiv_2510_02889/Dynamics.lean`](Papers/arxiv_2510_02889/Dynamics.lean)), which suffices for all Steps I–III and the convergence proofs.

### 7. Additional Explicit Hypotheses and Metric Formulations

Several standard hypotheses and norm choices that are implicit or left unstated in Assumption 1 and the prose statements of the preprint are made explicit in the Lean 4 statements:

- **Zero-delay self-loops (`hdiag` / `hself`) for ergodicity and slot-`0` division positivity**: Assumption 1 states only that $C$ is irreducible and column-stochastic, which does not exclude periodic directed cycles or zero diagonal entries. To guarantee primitivity (aperiodicity) of the essential class in Lemma 1 ([`Papers/arxiv_2510_02889/AugmentedErgodicity.lean`](Papers/arxiv_2510_02889/AugmentedErgodicity.lean)) and Lemma 3 ([`Papers/arxiv_2510_02889/SteinContraction.lean`](Papers/arxiv_2510_02889/SteinContraction.lean)), the formalization assumes a single positive zero-delay self-loop `hdiag : ∃ i₀, 0 < delayBlock C τ 0 i₀ i₀`. To guarantee that every agent's slot-$0$ scaling weight $(\widehat{\mathbf{y}}_k)_{(0, i)}$ remains strictly positive for all $k \ge 0$ (so that division in $\mathbf{z}_{k,i} = \mathbf{x}_{k,i}/\mathbf{y}_{k,i}$ is well-defined and uniformly bounded in Lemma 8, Lemma 5, and the convergence theorems in [`Papers/arxiv_2510_02889/Dynamics.lean`](Papers/arxiv_2510_02889/Dynamics.lean), [`Papers/arxiv_2510_02889/StepBounds.lean`](Papers/arxiv_2510_02889/StepBounds.lean), [`Papers/arxiv_2510_02889/Convergence.lean`](Papers/arxiv_2510_02889/Convergence.lean), and [`Papers/arxiv_2510_02889/NodewiseConvergence.lean`](Papers/arxiv_2510_02889/NodewiseConvergence.lean)), the formalization assumes uniform zero-delay self-loops `hself : ∀ i, 0 < delayBlock C τ 0 i i`.
- **Corollary 1 ($B$-connected time-varying networks)**: In [`Papers/arxiv_2510_02889/AugmentedSpectral.lean`](Papers/arxiv_2510_02889/AugmentedSpectral.lean) (`dobrushinCoeff_transpose_augProduct_le`, `spanSeminorm_transpose_augProduct_mulVec_le`, `tendsto_spanSeminorm_bConnected_augProduct`, `augProduct_entry_osc_le`), the formalization explicitly assumes $0 < B$, a uniform positive lower bound $\delta > 0$ on active link weights, and uniform zero-delay self-loops across all time steps. Because time-varying products of column-stochastic matrices need not converge to a fixed limit $\mathbf{Y}_\infty$, Corollary 1 is formalized in the weak-ergodicity form via Dobrushin span-seminorm contraction and entry-oscillation decay.
- **Lemma 3 (Stein Lyapunov metric `steinBlockNorm`)**: The proof of Lemma 3 in the preprint bounds $\|\overline{C}\mathbf{a} - \mathbf{Y}_\infty \overline{\mathbf{a}}\|$ using the unweighted $2$-norm $\|\overline{C} - \overline{C}_\infty\|_2$, which need not be strictly less than $1$ for non-normal delayed matrices even when $\rho(\overline{C} - \overline{C}_\infty) < 1$. In [`Papers/arxiv_2510_02889/SteinContraction.lean`](Papers/arxiv_2510_02889/SteinContraction.lean), Lemma 3 is formalized using the discrete-time Stein Lyapunov metric `steinBlockNorm` (`steinBlockNorm_augConsensusMatrix_contraction`), which yields a strict single-step contraction $\sigma \in (0, 1)$ and is proved uniformly equivalent to the Euclidean block norm `augEuclidNorm` (`steinBlockNorm_augEuclidNorm_bounds`).

## Source & Attribution

- **Title**: *Delay-Tolerant Augmented-Consensus-based Distributed Directed Optimization*
- **Author(s)**: Mohammadreza Doostmohammadian, Narahari Kasagatta Ramesh, Alireza Aghasi
- **Copyright**: Copyright © 2025 Mohammadreza Doostmohammadian, Narahari Kasagatta Ramesh, Alireza Aghasi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02889 (`arXiv:2510.02889v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical formulations, assumptions, lemmas, corollaries, and
linear convergence analysis in Sections 1–4 and the analytical classification objective in
Section 5.2 of `arXiv:2510.02889v1` (`elsarticle-delayopt_rev3_nocolor.tex`),
and omits only the empirical numerical simulation plots in Section 5 (`Fig. 1`–`Fig. 4`). All
theorems are formalized inside `namespace Papers.arxiv_2510_02889` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms:

- **Problem Formulation & Applications (Section 1)**: Global sum and average strongly convex,
  `L`-smooth objectives on `EuclideanSpace ℝ (Fin m)` (Eq. (1)), universal gradient-step
  contraction, and convexity, gradients, Lipschitz smoothness, and weight-space strong convexity
  for centralized hinge-loss SVM (Eq. (2)), smooth distributed SVM (Eq. (3)) with explicit
  smoothing gap bounds, distributed least squares (Eq. (4)), and regularized logistic regression
  (Eq. (5), Eqs. (75)–(76)).
- **Augmented Consensus Matrices & Spectral Properties (Section 2 & Lemmas 1–4, Corollary 1)**:
  Strong connectivity / irreducibility equivalence (Assumption 1), delay blocks $C_r$,
  column-stochasticity of the augmented matrix $\overline{C}$ (Eq. (6)), spectral radius
  comparison $\rho(\overline{A}) \le \rho(A)^{1/(1+\overline{\tau})}$ (Lemmas 2 and 4), Dobrushin
  span contraction for $B$-connected time-varying networks (Corollary 1), essential-class
  Perron–Frobenius theory and geometric convergence to the stationary vector (Lemma 1, including
  diagonal matrix Euclidean 2-norm form), and quadratic Stein-norm consensus contraction (Lemma 3).
- **DTAC-ADDOPT Dynamics & Convergence Analysis (Sections 3–4 & Lemmas 5–9, Remark 1)**: Delay-free
  ADD-OPT (Eqs. (8)–(11)), literal nodewise delayed DTAC-ADDOPT (Eqs. (12)–(15), Algorithm 1),
  augmented state-space form (Eqs. (17)–(20)) with exact delay-buffer unrolling, gradient-tracking
  conservation (Lemma 7), slot-`0` inverse weight bounds in entrywise and diagonal operator-norm
  form (Lemma 8), centralized gradient-step contraction (Lemma 9), small-gain spectral-radius
  criteria for $G(\alpha)$ and asymptotic delay-scaling Remark 1 (Lemma 6), the three-step error
  inequality $\mathbf{t}_k \le G \mathbf{t}_{k-1} + H_{k-1} \mathbf{s}_{k-1}$ (Lemma 5), geometric
  convergence of every agent's iterate to the unique global minimizer $\underline{\mathbf{z}}^*$
  for both the augmented dynamics (`Convergence.lean`) and literal nodewise Algorithm 1
  (`NodewiseConvergence.lean`), and concrete two-agent heterogeneous-delay instantiations. Six
  compiled-source discrepancies and additional explicit hypotheses are documented with compiling
  counterexamples and amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2510_02889/Errata.lean).

## Module Structure

| Module | Paper Section / Results | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_02889.lean`](Papers/arxiv_2510_02889/) | Umbrella export | Re-exports all modules of `Papers.arxiv_2510_02889` |
| [`DistributedObjective.lean`](Papers/arxiv_2510_02889/DistributedObjective.lean) | Section 1.1 (Eq. (1)), Lemma 9 | `globalObj`, `avgObj`, strong convexity, `L`-smoothness, unique minimizers, gradient-step contraction |
| [`Applications.lean`](Papers/arxiv_2510_02889/Applications.lean) | Section 1.2 (Eqs. (2)–(5)) | Hinge SVM, smooth D-SVM & smoothing gap, distributed least squares, and regularized logistic regression |
| [`MnistObjective.lean`](Papers/arxiv_2510_02889/MnistObjective.lean) | Section 5.2 (Eqs. (75)–(76)) | Distributed MNIST classification local and global objectives and gradients |
| [`GainMatrix.lean`](Papers/arxiv_2510_02889/GainMatrix.lean) | Section 3, Lemma 6, Remark 1, Eq. (44) | Small-gain `3 × 3` spectral-radius criterion, admissible step-size bound `α₃`, and delay-scaling Remark 1 |
| [`AugmentedBlockMatrix.lean`](Papers/arxiv_2510_02889/AugmentedBlockMatrix.lean) | Section 2.2 (Eq. (6)) | `delayBlock`, `augMatrix`, `augConsensusMatrix`, column-stochasticity, block vector norms |
| [`AugmentedSpectral.lean`](Papers/arxiv_2510_02889/AugmentedSpectral.lean) | Assumption 1, Lemmas 2 and 4, Corollary 1 | Support digraph strong-connectivity equivalence, spectral delay bound, and $B$-connected Dobrushin contraction |
| [`AugmentedStationary.lean`](Papers/arxiv_2510_02889/AugmentedStationary.lean) | Section 3, Lemma 3 | Essential class, irreducibility/primitivity, complement nilpotency, unique stationary vector |
| [`AugmentedErgodicity.lean`](Papers/arxiv_2510_02889/AugmentedErgodicity.lean) | Lemma 1 | Deflated augmented matrix Schur stability and geometric convergence to stationary projection |
| [`SteinContraction.lean`](Papers/arxiv_2510_02889/SteinContraction.lean) | Lemma 3 | Discrete-time Stein Lyapunov metric `steinBlockNorm` and single-step consensus contraction |
| [`Dynamics.lean`](Papers/arxiv_2510_02889/Dynamics.lean) | Section 3, Lemmas 1, 7, 8 | Delay-free ADD-OPT, nodewise and augmented DTAC-ADDOPT, buffer unrolling, diagonal weight bounds |
| [`StepBounds.lean`](Papers/arxiv_2510_02889/StepBounds.lean) | Section 4, Lemma 5 | Step-I, Step-II, Step-III error bounds, `dtacPerturbMatrix`, and matrix small-gain step inequality |
| [`Convergence.lean`](Papers/arxiv_2510_02889/Convergence.lean) | Section 4 | Linear convergence of augmented DTAC-ADDOPT (Eqs. (17)–(20)) and 2-agent witness |
| [`NodewiseConvergence.lean`](Papers/arxiv_2510_02889/NodewiseConvergence.lean) | Section 3 (Eqs. (12)–(15), Algorithm 1), Section 4 | Exact slot-`0` realization and linear convergence of literal nodewise Algorithm 1 and 2-agent witness |
| [`Errata.lean`](Papers/arxiv_2510_02889/Errata.lean) | `## Formalization Notes` | Compiling Lean 4 counterexamples for six compiled-source discrepancies |
