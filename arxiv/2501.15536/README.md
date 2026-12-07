# Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fan Xu, Wenhai Lai, and Kaiming Shen, *"Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC"* (`arXiv:2501.15536v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Fan Xu, Wenhai Lai, and Kaiming Shen, *"Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC"* (`arXiv:2501.15536v1`, `IS_edited.tex`).

### 1. Odd-$N$ Phase-Shift Reconstruction Formula in Lemma 1

- **Source location**: `IS_edited.tex` (`arXiv:2501.15536v1`), Section IV-B, proof of Lemma 1 (`\label{lemma feasible nu}`, lines 422–441).
- **Note**: In the sufficiency proof showing that every $\nu \in \mathcal{V}$ is realized by unit-modulus phase shifts $\{\theta_1, \dots, \theta_N\}$, when $N$ is odd the proof fixes $\psi_N$ and defines the remaining $N - 1$ auxiliary unit-modulus factors $\psi_1, \dots, \psi_{N-1}$ by
  $$\psi_n = \begin{cases} e^{j\left(\angle \frac{\bar{\nu}}{\alpha_2\alpha_3\xi_3} + \arccos\frac{|\bar{\nu}|}{\alpha_2\alpha_3 N}\right)}, & \text{if } n \text{ is even}, \\ \frac{2\bar{\nu}}{\alpha_2\alpha_3\xi_3 N} - e^{j\left(\angle \frac{\bar{\nu}}{\alpha_2\alpha_3\xi_3} + \arccos\frac{|\bar{\nu}|}{\alpha_2\alpha_3 N}\right)}, & \text{if } n \text{ is odd}, \end{cases}$$
  where $\bar{\nu} = \nu - \alpha_2\alpha_3\xi_3\psi_N$. Because there are $(N - 1)/2$ even/odd pairs among $n \in \{1, \dots, N - 1\}$, each pair sums to $\frac{2\bar{\nu}}{\alpha_2\alpha_3\xi_3 N}$, so the sum over $n = 1, \dots, N - 1$ equals $\frac{N - 1}{N}\frac{\bar{\nu}}{\alpha_2\alpha_3\xi_3}$ rather than $\frac{\bar{\nu}}{\alpha_2\alpha_3\xi_3}$ (the denominator should be $N - 1$ rather than $N$). In addition, the definition of $\psi_N$ for $|\nu| \le (N - 1)|\alpha_2\alpha_3|$ uses $\arccos\left(\frac{\alpha_2\alpha_3}{2|\nu|}\right)$, whose argument exceeds $1$ whenever $|\nu| < \frac{1}{2}\alpha_2\alpha_3$ (including $\nu = 0$), and for $|\nu| > (N - 1)|\alpha_2\alpha_3|$ writes $e^{j \frac{\nu}{\alpha_2\alpha_3\xi_3}}$ without the angle operator $\angle$.
- **Lean counterexample**: `Papers.arxiv_2501_15536.paperOddUnitSummands_three_one_ne` and `Papers.arxiv_2501_15536.paperOddUnitSummands_three_one_norm` in `Papers/arxiv_2501_15536/CircleDiskGeometry.lean` verify at $N = 3$ and $u = 1$ (where $\|1\| \le 3$ and $\frac{1}{2\|1\|} = \frac{1}{2} \in [-1, 1]$) that all three coordinates of `paperOddUnitSummands 3 1` have unit modulus while their sum is not equal to $1$.
- **Amended formalization**: `Papers.arxiv_2501_15536.unitSummands`, `unitSummands_norm`, and `unitSummands_sum` in `Papers/arxiv_2501_15536/CircleDiskGeometry.lean`, together with `Papers.arxiv_2501_15536.synthesizePhaseShift`, `synthesizePhaseShift_unitModulus`, and `reflectedChannelVar_synthesizePhaseShift` in `Papers/arxiv_2501_15536/FeasibleRegion.lean`, construct valid unit-modulus phase shifts summing to any $\nu$ with $\|\nu\| \le N\alpha_2\alpha_3$ for all $N \ge 2$ (setting $\psi_N = 1$ when $\|u\| \le N - 2$ and $\psi_N = u / \|u\|$ when $N - 2 < \|u\| \le N$, and dividing by $N - 1 = 2k$ on the first $N - 1$ coordinates).

### 2. Single-Element ($N = 1$) Feasible Region Boundary in Lemma 1

- **Source location**: `IS_edited.tex` (`arXiv:2501.15536v1`), Section IV-B, Lemma 1 (`\label{lemma feasible nu}`, lines 399–443).
- **Note**: Lemma 1 states without restricting $N \ge 2$ that the feasible region of $\nu$ is
  $$\mathcal{V} = \left\{\nu : |h_1 + \xi_2 \nu|^2 \ge \frac{\eta \sigma^2}{P},\; |\nu| \le N\alpha_2\alpha_3\right\}.$$
  When $N = 1$ and $\alpha_2\alpha_3 > 0$, a single unit-modulus phase shift $|\theta_1| = 1$ constrains $|\nu| = |\alpha_2\alpha_3\xi_3\theta_1[\bm{\xi}_I(\psi_3^{\mathrm{AoD}})]_1[\bm{\xi}_I(\psi_2^{\mathrm{AoA}})]_1| = \alpha_2\alpha_3$ rather than allowing the interior disk $|\nu| < \alpha_2\alpha_3$. Thus $\mathcal{V}$ coincides with the feasible region for all $N \ge 2$ (and trivially $N = 0$), whereas for $N = 1$ the inequality $|\nu| \le N\alpha_2\alpha_3$ is necessary (`norm_reflectedChannelVar_le`) but equality $|\nu| = \alpha_2\alpha_3$ is required.
- **Lean counterexample**: `Papers.arxiv_2501_15536.nuFeasibleSet_one_counterexample` in `Papers/arxiv_2501_15536/FeasibleRegion.lean` constructs a regular single-element system (`M = 1`, `N = 1`, $\alpha_1 = 2$, $\alpha_2 = 1$, $\alpha_3 = 1$, unit reference phases and steering vectors, $P = 1$, $\sigma^2 = 1$, $\eta = 1$) for which $\nu = 0 \in \mathcal{V}$ ($|2 + 0|^2 = 4 \ge 1$ and $|0| \le 1$) admits no unit-modulus phase shift $\theta : \mathrm{Fin}\ 1 \to \mathbb{C}$ with `reflectedChannelVar p θ = 0`.
- **Amended formalization**: `Papers.arxiv_2501_15536.norm_reflectedChannelVar_of_one` and `Papers.arxiv_2501_15536.synthesizePhaseShift_isFeasible_one` establish the exact $N = 1$ circle characterization $|\nu| = \alpha_2\alpha_3$, and `Papers.arxiv_2501_15536.mem_nuFeasibleSet_iff_exists_phaseShift` establishes the full equivalence with $\mathcal{V}$ for all $N \ge 2$.

### 3. Candidate Count in Section IV-B

- **Source location**: `IS_edited.tex` (`arXiv:2501.15536v1`), Section IV-B, lines 468–470.
- **Note**: The prose introducing the closed-form solutions states *"There are 6 candidates for the point closest to $-\frac{b}{a}$"* immediately before listing seven distinct candidate expressions $\nu_1, \dots, \nu_7$ (which Algorithm 1 correctly describes as *"the seven candidates $\mathcal{S} = \{\nu_1, \dots, \nu_7\}$"*).
- **Amended formalization**: `Papers.arxiv_2501_15536.paperCandidateFinset` in `Papers/arxiv_2501_15536/GeometricSolver.lean` includes all seven candidates `paperCandidate1` through `paperCandidate7`, and `Papers.arxiv_2501_15536.exists_paperCandidate_isMinOn` proves that minimizing over the feasibility-filtered subset of all seven candidates attains the global minimum over $\mathcal{V}$.

## Source & Attribution

- **Title**: *Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC*
- **Author(s)**: Fan Xu, Wenhai Lai, Kaiming Shen
- **Copyright**: Copyright © 2025 Fan Xu, Wenhai Lai, Kaiming Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15536 (`arXiv:2501.15536v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

Consider a wireless network in which an unauthorized dual-functional base station (DFBS) equipped with one transmit antenna and $M$ radar receive antennas serves a single-antenna user terminal over $L$ channel uses while attempting to estimate the user's angle of arrival (AoA) $\psi_4^{\mathrm{AoA}}$ from radar echoes. An $N$-element passive intelligent surface (IS) with unit-modulus diagonal phase shifts $\bm{\Theta} = \mathrm{diag}(\theta_1, \dots, \theta_N)$ ($|\theta_n| = 1$) reconfigures the wireless channels to degrade unauthorized AoA sensing while satisfying a downlink communication signal-to-noise ratio (SNR) threshold $\eta$.

All formalizable mathematical definitions, channel models, maximum-likelihood (ML) profile reductions, expectation identities, feasible-region equivalences, quadratic reformulations, closed-form candidate projections, and simulation network parameterizations/benchmarks from Sections II–V of `arXiv:2501.15536v1` are formalized under standard Lean axioms:

1. **System and LoS Channel Model**: Signal and radar echo equations, communication SNR constraint, inner-product sensing utility, uniform linear array (ULA) and uniform planar array (UPA) steering vectors, and co-located transmit/receive line-of-sight (LoS) channel parameterizations.
2. **ML AoA Estimation & Expectation Reformulation**: Vectorized rank-one ML objective, closed-form optimal complex nuisance gain $\tilde{\alpha}(\psi')$, profile-likelihood equivalence reducing AoA estimation to maximizing $|\mathbf{x}^\top \tilde{\mathbf{Y}}_R^H \bm{\xi}_R(\psi')|^2$, and Bochner expectation identity showing that averaging over random transmit symbols and zero-mean uncorrelated receiver noise reduces correlation maximization to maximizing the inner-product utility $\left|(\mathbf{h}_4 + \mathbf{H}_5 \bm{\Theta} \mathbf{h}_3)^H \bm{\xi}_R(\psi')\right|$. (In Section IV-A of the preprint, replacing the random sample-average $\arg\max_{\psi'}$ distortion objective with minimizing this inner-product utility at the ground-truth AoA $\psi_4^{\mathrm{AoA}}$ is a modeling approximation; the resulting inner-product utility optimization problem is then solved globally without further approximation.)
3. **Reflected-Channel Feasible Region**: Reduction of $\bm{\Theta}$ to the scalar reflected-channel variable $\nu = \alpha_2 \mathbf{h}_3^\top \bm{\Theta} \bm{\xi}_I(\psi_2^{\mathrm{AoA}})$, necessity of $\nu \in \mathcal{V}$ for all $N$, explicit unit-modulus phase-shift reconstruction from any $\nu \in \mathcal{V}$ for $N \ge 2$ (and $N = 0$), and exact circle characterization at $N = 1$.
4. **Closed-Form Geometric Solver (Algorithm 1)**: Exact quadratic expansion $a|\nu|^2 + 2\Re(b^*\nu) + |\alpha_1|^2 M^2$, equivalence with Euclidean projection of $-b/a$ onto the compact annular-lune feasible region $\mathcal{V}$, proof that at least one of the seven explicit geometric candidates $\nu_1, \dots, \nu_7$ achieves the global minimum over $\mathcal{V}$, and end-to-end global optimality of the reconstructed phase shifts over all feasible unit-modulus configurations.
5. **Simulation Network & Benchmarks**: 3D coordinates, log-distance path-loss model, array phase offsets, exact feasibility threshold, concrete intended-domain non-vacuity and global optimality verification on the 4-antenna / 300-element simulation configuration, and algebraic characterizations of the exhaustive-search and max-inner benchmark objectives. (The Monte Carlo plots in Section V are numerical experiments rather than formal theorems.)

## Module Structure

| Module | Source Section (`IS_edited.tex`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_15536.SystemModel` | Sections II, III & V | `IsUnitModulus`, `phaseShiftMatrix`, `effectiveDirectChannel`, `echoSignal`, `assumedEchoSignal`, `commSNR`, `innerProductUtility`, `IsFeasiblePhaseShift`, `ulaSteering`, `upaSteering`, `LoSChannelParams`, `IsRegularLoSParams`, `ulaUpaLoSChannelParams` |
| `Papers.arxiv_2501_15536.MaximumLikelihood` | Sections III & IV-A | `mlRankOneModel`, `mlObjective`, `mlOptimalGain`, `ml_gain_minimizes`, `mlAngleCorrelation`, `ml_profile_likelihood_identity`, `ml_aoa_isMinOn_iff_isMaxOn`, `echo_correlation_decomp`, `expected_echo_correlation`, `integral_echo_correlation_isMaxOn_iff` |
| `Papers.arxiv_2501_15536.CircleDiskGeometry` | Section IV-B | `evenUnitSummands`, `unitSummands`, `unitSummands_norm`, `unitSummands_sum`, `paperOddUnitSummands_three_one_ne`, `annularLuneSet`, `isCompact_annularLuneSet`, `geomCand1`..`geomCand7`, `geomCandidateSet`, `exists_geomCand_isMinOn` |
| `Papers.arxiv_2501_15536.FeasibleRegion` | Section IV-B (Lemma 1) | `reflectedChannelVar`, `innerProductUtilityNu`, `nuFeasibleSet`, `nuFeasibleSet_eq_annularLuneSet`, `reflectedChannelVar_mem_nuFeasibleSet`, `norm_reflectedChannelVar_of_one`, `nuFeasibleSet_one_counterexample`, `synthesizePhaseShift`, `mem_nuFeasibleSet_iff_exists_phaseShift`, `isMinOn_innerProductUtility_iff_nu` |
| `Papers.arxiv_2501_15536.GeometricSolver` | Section IV-B (Algorithm 1) | `quadCoeffA`, `quadCoeffB`, `quadObjectiveNu`, `innerProductUtilityNu_sq_eq`, `quadCoeffA_mul_distSq_eq`, `paperCandidate1`..`paperCandidate7`, `paperCandidateFinset`, `feasibleCandidateFinset`, `exists_paperCandidate_isMinOn`, `algorithm1Nu`, `algorithm1PhaseShift`, `algorithm1_nu_optimal`, `algorithm1_phaseShift_optimal` |
| `Papers.arxiv_2501_15536.SimulationModel` | Section V | `simPoint3D`, `simDFBSPos`, `simUserPos`, `simISPos`, `logDistancePathLoss`, `simXi₁`..`simXi₅`, `simLoSParams`, `nuFeasibleSet_nonempty_iff`, `sim_intended_domain_nonvacuous`, `exhaustiveAoADistortion`, `maxInnerObjectiveNu`, `maxInnerObjectiveNu_eq` |
