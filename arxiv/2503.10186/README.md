# Formalization of `arXiv:2503.10186v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Convergence and Connectivity: Dynamics of Multi-Agent Q-Learning in Random Networks*
- **Authors**: Dan Leonte, Aamal Hussain, Raphaël Huser, Francesco Belardinelli, Dario Paccagnan
- **Source**: `arXiv:2503.10186v2` (`cs.MA`, `cs.AI`, `cs.GT`, `math.DS`)

## Scope

This repository formalizes the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2503.10186v2` in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Network Polymatrix Games, Logit QRE, Variational Characterization, and Q-Learning Dynamics)**:
  - Network polymatrix games on simple graphs `SimpleGraph V` over Euclidean product spaces `EuclideanSpace ℝ (Σ k : V, Act k)`, joint strategy simplices, Nash equilibria (connected to `GameTheory.IsNashEquilibriumOn`), logit Quantal Response Equilibria (QRE), existence via Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex`), and equivalence between QRE and fixed points of the discrete-time Q-learning update (`PolymatrixQRE.lean`).
  - Pseudo-gradient and entropy-regularized variational inequality formulation (`GameTheory.IsVariationalInequalitySol`), strong monotonicity of the negative-entropy gradient on the simplex, and uniqueness of QRE for monotone games (`VariationalQRE.lean`).
  - Continuous-time Q-learning dynamics (QLD), global forward-invariant ODE trajectory existence and uniqueness on `interiorSimplex` via Picard–Lindelöf in Boltzmann log-coordinates (`qldTrajectory`, `qld_exists_global_trajectory`, `qld_trajectory_unique_on_Ici`), Kullback–Leibler divergence Lyapunov function, Lyapunov stability, and unconditional global asymptotic convergence via Barbalat's lemma (`QLearningDynamics.lean`).
- **Section 3 & Appendices B–C (Concentration of Adjacency Spectral Radius and Convergence in Random Networks)**:
  - Intrinsic matrix Bernstein operator-norm tail and quantile concentration bounds for sums of independent centered symmetric matrices (`MatrixBernstein.lean`).
  - Spectral-radius concentration bounds for independent-edge symmetric Bernoulli random graphs, Erdős–Rényi graphs (`SimpleGraph.binomialRandom`), and balanced Stochastic Block Model graphs (`sbmRandomGraph`) (`RandomGraphs.lean`).
  - Intensity of identical interests $\delta_I = \max_{(k,l) \in \mathcal{E}} \|A^{kl} + (A^{lk})^\top\|_2$, uniform bimatrix edge structure (Assumption 1), forward/backward half-edge Kronecker decomposition of the game pseudo-gradient, the deterministic spectral-radius convergence criterion $T_k > \delta_I \cdot \rho(G)$ (Lemma 1), and the repaired high-probability convergence theorems and unconditional `interiorSimplex` flow corollaries for Erdős–Rényi and Stochastic Block Model networks (Theorems 1–2) (`SpectralConvergence.lean`).
- **Section 4 (Benchmark Network Game Models) & Formalization notes**:
  - Formalization of the Network Shapley, Network Sato, and Conflict Network games from Section 4 together with intensity bounds and separation from Assumption 1, plus executable strict-interior Lean counterexamples to the omission of $\delta_I$ in the literal inequalities of Theorems 1 and 2 (`BenchmarkGames.lean`, `## Formalization Notes`).
  - Empirical Monte Carlo simulation plots in Section 4 (`er_heatmap.pdf`, `sato_min_t.pdf`, `shapley_min_t.pdf`, `conflict_min_t.pdf`, `sato_sbm_heatmap.pdf`, `histogram_200_agents.pdf`) and Appendix D simulation protocols are empirical evaluations outside the formal theorem scope.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Linear algebra & Kronecker preliminaries | [`MatrixTools.lean`](Papers/arxiv_2503_10186/MatrixTools.lean) | `l2_opNorm_eq_sqrt_lambdaMax_transpose_mul_self`, `isSymm_l2_opNorm_eq_realSpectralRadius`, `le_minEigenvalue_add`, `l2_opNorm_kronecker` |
| Section 2.1–2.2: Polymatrix games, Nash, QRE, discrete Q-learning | [`PolymatrixQRE.lean`](Papers/arxiv_2503_10186/PolymatrixQRE.lean) | `NetworkPolymatrixGame`, `jointSimplex`, `IsNashEquilibrium`, `IsQRE`, `exists_isQRE`, `discreteQUpdate`, `isQRE_boltzmannJointStrategy_of_fixedPoint` |
| Section 2.2 & Appendix B: Variational inequalities & QRE uniqueness | [`VariationalQRE.lean`](Papers/arxiv_2503_10186/VariationalQRE.lean) | `pseudoGrad`, `regPseudoGrad`, `isQRE_iff_isVariationalInequalitySol`, `IsMonotoneGame`, `existsUnique_isQRE_of_isMonotoneGame` |
| Appendix C (Lemma 8, Corollary 1): Matrix Bernstein inequality | [`MatrixBernstein.lean`](Papers/arxiv_2503_10186/MatrixBernstein.lean) | `matrix_bernstein_norm`, `matrix_bernstein_norm_le`, `matrixBernsteinThreshold`, `matrix_bernstein_quantile` |
| Section 3 (Lemma 2, Lemma 3) & Appendix C (Lemma 9) | [`RandomGraphs.lean`](Papers/arxiv_2503_10186/RandomGraphs.lean) | `IsIndepEdgeRandomGraph`, `indepEdge_fluctuation_spectralRadius_prob`, `binomialRandom_eq_indepEdgeMeasure`, `sbmRandomGraph`, `er_spectralRadius_bound`, `sbm_spectralRadius_bound` |
| Section 2.3 & Appendix B: Continuous-time QLD, global ODE flow & KL stability | [`QLearningDynamics.lean`](Papers/arxiv_2503_10186/QLearningDynamics.lean) | `qldField`, `qldTrajectory`, `qld_exists_global_trajectory`, `qld_trajectory_unique_on_Ici`, `klLyapunov`, `hasDerivAt_klLyapunov_comp`, `qld_global_convergence_of_isMonotoneGame` |
| Section 3 (Definition 3, Lemma 1, Theorems 1–2) | [`SpectralConvergence.lean`](Papers/arxiv_2503_10186/SpectralConvergence.lean) | `intensityOfIdenticalInterests`, `IsBimatrixNetworkGame`, `offDiagPayoffMatrix_eq_kronecker`, `qld_spectralRadius_convergence`, `qld_spectralRadius_global_convergence`, `er_qld_convergence`, `er_qld_global_convergence`, `sbm_qld_convergence`, `sbm_qld_global_convergence` |
| Section 4 (Game models) & Section 3 formalization notes counterexamples | [`BenchmarkGames.lean`](Papers/arxiv_2503_10186/BenchmarkGames.lean) | `networkShapleyGame`, `networkSatoGame`, `IsConflictNetworkGame`, `not_existsUnique_isQRE_er_without_intensity_factor`, `not_existsUnique_isQRE_sbm_without_intensity_factor` |
| Umbrella export | [`../arxiv_2503_10186.lean`](Papers/arxiv_2503_10186/) | Re-exports all modules above |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Dan Leonte, Aamal Hussain, Raphaël Huser, Francesco Belardinelli, and Dario Paccagnan, *"Convergence and Connectivity: Dynamics of Multi-Agent Q-Learning in Random Networks"* (`arXiv:2503.10186v2`), together with executable Lean 4 counterexamples and sharp amended theorems.

### Entry 1: Omission of the intensity factor $\delta_I$ in Theorems 1 and 2

- **Source location**: `tex_files/convergence.tex` (`arXiv:2503.10186v2`), Theorem 1 (lines 114–120) and Theorem 2 (lines 122–134).
- **Statement in source**:
  - Theorem 1 states that if $T_k(N) > \rho^{ER}$ for all agents $k \in \mathcal{N}$, then with probability at least $1 - \epsilon$ there is a unique QRE $\mathbf{x}^* \in \Delta$ and all trajectories of the continuous-time Q-learning dynamics converge to $\mathbf{x}^*$.
  - Theorem 2 states that if $T_k(N) > \rho^{SB}$ for all agents $k \in \mathcal{N}$, then with probability at least $1 - \epsilon$ there is a unique QRE $\mathbf{x}^* \in \Delta$ and all trajectories of the continuous-time Q-learning dynamics converge to $\mathbf{x}^*$.
- **Note**: In both theorems, the factor $\delta_I = \|A + B^\top\|_2$ (the intensity of identical interests defined in Definition 3, line 11, and appearing in Lemma 1, line 37: $T_k > \delta_I \cdot \rho(G)$) was omitted from the lower bound on $T_k(N)$. Combining Lemma 1 ($T_k > \delta_I \cdot \rho(G)$) with Lemma 2 ($\rho(G) \le \rho^{ER}$ with probability $> 1 - \epsilon$) and Lemma 3 ($\rho(G) \le \rho^{SB}$ with probability $> 1 - \epsilon$) yields the sufficient conditions $T_k(N) > \delta_I \cdot \rho^{ER}$ and $T_k(N) > \delta_I \cdot \rho^{SB}$, respectively. When $\delta_I > 1$, the unscaled inequalities $T_k(N) > \rho^{ER}$ and $T_k(N) > \rho^{SB}$ allow exploration rates $T_k \in (\rho^{ER}, \delta_I \cdot \rho^{ER})$ for which multiple QREs exist and global convergence to a unique QRE fails.
- **Lean counterexamples**: Formalized in [`Papers/arxiv_2503_10186/BenchmarkGames.lean`](Papers/arxiv_2503_10186/BenchmarkGames.lean):
  - `erCounterexampleGame`: a two-agent, two-action symmetric coordination network game satisfying Assumption 1 with $A = B = 100 I_2$ ($\delta_I = \|A + B^\top\|_2 = 200$).
  - `erSpectralRadiusBound_counterexample_lt_four` and `sbmSpectralRadiusBound_counterexample_lt_four`: prove $\rho^{ER} < 4$ at strict interior edge probability $p = 3/4 \in (0, 1)$ ($N = 2$, $\epsilon = 1/2$) and $\rho^{SB} < 4$ for the balanced two-community SBM ($N = 2$, $C = 2$, $p_c = 1/2 \in (0, 1)$, $q = 3/4 \in (0, 1)$, $\epsilon = 1/2$), so $T_0 = T_1 = 4 > \rho^{ER}$ and $T_0 = T_1 = 4 > \rho^{SB}$ hold.
  - `exists_two_isQRE_erCounterexampleGame_top`: proves on the complete 2-vertex graph $K_2$ that `erCounterexampleGame` at $T_0 = T_1 = 4$ admits at least two distinct logit QREs (the uniform strategy profile $(1/2, 1/2)$ and an asymmetric equilibrium with $x_{k,0} \in [3/4, 1]$).
  - `not_existsUnique_isQRE_er_without_intensity_factor` and `not_existsUnique_isQRE_sbm_without_intensity_factor`: prove that under strict-interior Erdős–Rényi (`p = 3/4 ∈ (0, 1)`) and strict-interior two-community balanced SBM (`N = 2, C = 2, p_c = 1/2, q = 3/4 ∈ (0, 1)`), the probability of having a unique QRE is at most $1/4 < 1 - 1/2$.
- **Amended theorems**: Formalized in [`Papers/arxiv_2503_10186/SpectralConvergence.lean`](Papers/arxiv_2503_10186/SpectralConvergence.lean):
  - `er_qld_convergence` and `er_qld_global_convergence`: restore the hypothesis `∀ k, ‖A + Bᵀ‖ * erSpectralRadiusBound N p ε < T k`.
  - `sbm_qld_convergence` and `sbm_qld_global_convergence`: restore the hypothesis `∀ k, ‖A + Bᵀ‖ * sbmSpectralRadiusBound N C (fun c ↦ (pComm c : ℝ)) q ε < T k`.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser, Francesco Belardinelli, Dario Paccagnan, *"Convergence and Connectivity: Dynamics of Multi-Agent Q-Learning in Random Networks"*, `arXiv:2503.10186` (v1), <https://arxiv.org/abs/2503.10186>. Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
