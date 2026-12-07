# Time-Delayed Opinion Dynamics with Leader-Follower Interactions (`arXiv:2508.08157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, remark, and theorem of
`arXiv:2508.08157v1` (`Notes_11_08_2025-v2.tex`, updated
2026-03-31; `v1` submitted 2025-08-11), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_08157`.

## Source & Attribution

- **Title**: *Time-delayed opinion dynamics with leader-follower interactions: consensus, stability, and mean-field limits*
- **Author(s)**: Young-Pil Choi, Chiara Cicolani, Cristina Pignotti
- **Copyright**: Copyright © 2025 Young-Pil Choi, Chiara Cicolani, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08157 (`arXiv:2508.08157v1`, updated 2026-03-31; `v1` submitted 2025-08-11); DOI: https://doi.org/10.4310/CMS.260326190826; *Communications in Mathematical Sciences* (International Press)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`EuclideanSpace ℝ (Fin d)` for opinion space $\mathbb{R}^d$, `MeasureTheory.ProbabilityMeasure`
for Borel probability measures, `MeasureTheory.Measure.map` for pushforwards,
`TauCeti.wassersteinEDist` for $p$-Wasserstein and $\infty$-Wasserstein distances
($1 \le p \le \infty$), `TauCeti.Probability.empiricalMeasureOfFintype` for empirical measures,
and `TauCeti.IsContinuityEquation` for weak continuity equations. No custom axioms or external
megatheorems are used.

### Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2508.08157.lean` | Top-level umbrella re-exporting all modules for `arXiv:2508.08157v1` |
| `Papers/arxiv-2508.08157/Defs.lean` | Weight kernels, delayed particle ODE (System (1.1)), diameters (Definition 1.1), mean-field velocities (fluxes (1.7), (1.10)–(1.11)), weak continuity formulation (Definition 1.4), and `TauCeti.IsContinuityEquation` bridges |
| `Papers/arxiv-2508.08157/Supports.lean` | Bounded-support measures, uniform compact support, `W_∞`-continuity (`IsWInftyContinuousOn`), support diameters ($d^\nu$, $d^{\mu,\nu}$, $D_0^\nu$, $D_0^{\mu,\nu}$), and empirical-measure bridges |
| `Papers/arxiv-2508.08157/ParticleODE.lean` | Global particle and leader ODE well-posedness, `C¹` leader regularity, uniform norm bounds (Lemma 2.4), and concrete particle witness |
| `Papers/arxiv-2508.08157/ParticleProjections.lean` | Directional projection extrema and invariance (Lemma 2.1), pairwise window bounds and monotonicity (Lemma 2.2, Remark 2.3), kernel lower bounds (Remark 2.5 and `not_remark25_psi_min_bound`), and directional contraction (Lemma 2.6, Section 2.2 leader-only remark) |
| `Papers/arxiv-2508.08157/ParticleConsensus.lean` | One-step discrete-time diameter contraction (Lemma 2.8 and zero-delay sharpness `not_lemma6_zero_delay`) and global exponential consensus decay with population-independent rate (Theorem 1.2) |
| `Papers/arxiv-2508.08157/StabilityHelpers.lean` | Delayed integral Grönwall inequality, leader $\ell^p$/$\ell^\infty$ distances, and characteristic-flow $L^p$ coupling estimates |
| `Papers/arxiv-2508.08157/WassersteinStability.lean` | Quantitative $p$-independent $W_p$ ($1 \le p \le \infty$) stability estimates for Case (i) and Case (ii) mean-field solutions (Lemma 4.2 and Lemma 4.3) |
| `Papers/arxiv-2508.08157/MeanFieldSolver.lean` | Nonlocal velocity Lipschitz and boundedness bounds (Lemma 3.1 and Lemma 3.2) and step-by-step Banach–Picard delayed continuity solver |
| `Papers/arxiv-2508.08157/MeanFieldExistence.lean` | Global and finite-horizon existence, uniqueness, `C¹` leader regularity, `W_∞`-continuity, uniform compact support, characteristic pushforwards (eq. (1.13)), and empirical solutions (Theorem 1.5) |
| `Papers/arxiv-2508.08157/PathApprox.lean` | Path-space empirical approximation on $[-\tau, 0]$, Markov $W_1$ support proximity, right-continuity of `particleConsensusRate`, and initial radius/diameter transfer bounds |
| `Papers/arxiv-2508.08157/MeanFieldLimit.lean` | $(W_\infty, \ell^\infty)$-Lipschitz continuity of opinion support diameters, empirical-leader bridge from Case (i) (eq. (1.6)) to Case (ii) (eq. (1.8)), and quantitative Section 4.2 mean-field limit convergence |
| `Papers/arxiv-2508.08157/MeanFieldConsensus.lean` | Unconditional exponential consensus decay in Case (i) and Case (ii) and unified well-posedness and consensus synthesis (Theorem 1.5) |
| `Papers/arxiv-2508.08157/DiskWitness.lean` | Non-atomic 2D Lebesgue disk curves, global atomlessness (`NullSingletonClass`) along characteristic flows, and intended-domain non-vacuity witnesses |

### Source-to-Lean Correspondence

| Source item (`Notes_11_08_2025-v2.tex`) | Lean declaration(s) in `Papers.arxiv_2508_08157` |
| :--- | :--- |
| Particle ODE system (1.1), weights (1.2), initial data (1.3)–(1.4) | `IsWeightKernel`, `IsLipWeightKernel`, `particleLeaderRHS`, `particleFollowerRHS`, `IsParticleSol`, `existsUnique_isParticleSol` |
| Definition 1.1 (global diameter (1.5), $D_n$) | `particleDiam`, `particleWindowDiam` |
| Theorem 1.2 (exponential consensus decay) | `particle_consensus_decay`, `particleDiam_le_exp_consensusRate_of_radius_le`, `exists_uniform_consensus_decay` |
| Mean-field systems (1.6)–(1.11), diameters $d^\nu$, $d^{\mu,\nu}$, $D_0^\nu$, $D_0^{\mu,\nu}$ | `caseOneVel`, `caseTwoLeaderVel`, `caseTwoFollowerVel`, `IsCaseOneSol`, `IsCaseTwoSol`, `caseOneDiam`, `caseTwoDiam`, `caseOneInitDiam`, `caseOneNativeInitDiam`, `caseTwoInitDiam`, `caseTwoNativeInitDiam` |
| Definition 1.3 (push-forward measure) | `MeasureTheory.Measure.map` |
| Definition 1.4 (weak continuity formulation (1.12)) | `IsMeasureContinuitySol`, `IsMeasureContinuitySol.toTauCetiIsContinuityEquation`, `isMeasureContinuitySol_of_isContinuityEquation` |
| Theorem 1.5 (mean-field well-posedness, push-forward (1.13), and consensus) | `existsUnique_caseOneSol_and_consensus`, `existsUnique_caseOneSol_and_consensus_window`, `existsUnique_caseTwoSol_and_consensus`, `existsUnique_caseTwoSol_and_consensus_window`, `exists_caseOneSol`, `eqOn_of_isCaseOneSol`, `exists_caseTwoSol`, `eqOn_of_isCaseTwoSol`, `caseOne_consensus_decay_of_isCaseOneSol`, `caseTwo_consensus_decay_of_isCaseTwoSol` |
| Lemma 2.1 (directional projection invariance (2.2)–(2.3)) | `projWindowMax`, `projWindowMin`, `inner_le_projWindowMax_of_isParticleSol`, `projWindowMin_le_inner_of_isParticleSol` |
| Lemma 2.2 (uniform pairwise bounds (2.5)–(2.7)) & Remark 2.3 | `norm_sub_le_particleWindowDiam`, `particleWindowDiam_succ_le`, `antitone_particleWindowDiam`, `particleDiam_le_particleWindowDiam` |
| Lemma 2.4 (uniform trajectory ball bound) | `norm_le_particleInitRadius_of_isParticleSol`, `norm_le_leaderInitRadius_of_isLeaderSolOn` |
| Remark 2.5 (kernel positivity lower bounds) | `ballKernelMin_le_particleWeights`, `kernelMinBound_le_particleWeights` (see `## Formalization Notes` and `not_remark25_psi_min_bound`) |
| Lemma 2.6 (directional contraction (2.8)–(2.10)) & Section 2.2 leader-only remark | `directional_contraction_of_isParticleSol`, `leader_directional_contraction_of_isParticleSol` |
| Lemma 2.8 (`\label{6}`, contraction constant (2.15)) | `particleDiam_mul_delay_le`, `exists_particleDiam_mul_delay_le` (with zero-delay sharpness `not_lemma6_zero_delay`) |
| Lemma 3.1 (Case (i) velocity Lipschitz & boundedness (3.1)–(3.2)) | `caseOneVel_lipschitz_and_bounded`, `exists_caseOneVel_lipschitz_and_bounded` |
| Lemma 3.2 (Case (ii) velocity Lipschitz & boundedness) | `caseTwoVel_lipschitz_and_bounded`, `exists_caseTwoVel_lipschitz_and_bounded` |
| Definition 4.1, Lemma 4.2 (Case (i) stability), & Lemma 4.3 (Case (ii) stability) | `TauCeti.wassersteinEDist`, `caseOne_wasserstein_stability_of_radius`, `caseOne_wasserstein_stability`, `caseTwo_wasserstein_stability_of_radius`, `caseTwo_wasserstein_stability` |
| Section 4.2 Mean-field limit & consensus passage | `isCaseOneSol_empiricalMeasureOfFintype`, `isCaseTwoSol_empiricalMeasureOfFintype`, `isCaseTwoSol_of_isCaseOneSol_empiricalLeader`, `caseOne_empirical_meanField_limit`, `tendsto_caseOne_empirical_WInfty`, `caseTwo_hybrid_meanField_limit`, `tendsto_caseTwo_hybrid_WInfty` |

## Formalization Notes

- **Remark 2.5 (`\label{2.5}`, `Notes_11_08_2025-v2.tex`, line 602, `arXiv:2508.08157v1`)**:
  In the compiled source (lines 600–605), the lower bound for the follower-follower interaction weight
  $\phi(x_i(t), x_j(t - \tau_2))$ on the closed ball $|z_1|, |z_2| \le C_0$ is written as
  `\phi(x_i(t), x_j(t-\tau_2)) \ge \phi_0 := \min_{|z_1|,|z_2| \le C_0} \psi(z_1, z_2) > 0`, with
  `\psi` appearing inside the minimum defining `\phi_0` in place of `\phi`. Because `\psi` and
  `\phi` are independent positive, bounded, Lipschitz continuous kernels, `\min \psi` can exceed
  `\phi(x_i(t), x_j(t - \tau_2))` (for instance, `\psi \equiv 2` and `\phi = \rho \equiv 1` with
  `d = 1`, `m = 2`, `N = 3`, `\tau_1 = \tau_2 = 1`, and constant equilibrium trajectories at `e_0`).
  Downstream in the proof of Lemma 2.8 (`\label{6}`, lines 781 and 792), `\phi_0` is used as the
  lower bound for `\phi`, matching the intended definition `\phi_0 := \min_{|z_1|,|z_2| \le C_0} \phi(z_1, z_2)`.
  The formalization includes the standard-Lean-axioms counterexample
  `Papers.arxiv_2508_08157.not_remark25_psi_min_bound` (satisfying `2 ≤ m < N`, `0 < τ₁`,
  `0 < τ₂`, and `IsLipWeightKernel` on all three kernels) alongside the intended lower bounds
  `Papers.arxiv_2508_08157.ballKernelMin_le_particleWeights` and
  `Papers.arxiv_2508_08157.kernelMinBound_le_particleWeights` (`ParticleProjections.lean`).
- **Lemma 2.8 (`\label{6}`, `Notes_11_08_2025-v2.tex`, line 727, `arXiv:2508.08157v1`)**:
  The one-step contraction factor $C = 1 - \frac{\Lambda}{2K}(1 - e^{-K\tau}) \in (0, 1)$ requires
  strictly positive maximal delay $\tau = \max\{\tau_1, \tau_2\} > 0$, as confirmed by
  `Papers.arxiv_2508_08157.not_lemma6_zero_delay` (`ParticleConsensus.lean`). Theorem 1.2
  (`particle_consensus_decay`, `exists_uniform_consensus_decay`) is proved unconditionally for all
  $\tau_1, \tau_2 \ge 0$, handling $\tau = 0$ directly via `particleDiam_zero_delay_decay`.
- **Definition 4.1 (`Notes_11_08_2025-v2.tex`, line 1285, `arXiv:2508.08157v1`)**: In the display
  formula recalling the $p$-Wasserstein distance for $1 \le p < \infty$, the integrand is written as
  $|x - y|$ rather than $|x - y|^p$ (whereas lines 1314, 1323, 1327, 1331, and 1389 in the proof of
  Lemma 4.2 write $|x - y|^p$). All Wasserstein statements are formalized using the canonical
  $p$-Wasserstein extended distance `TauCeti.wassersteinEDist`.
- **Optimal transport couplings and mean-field consensus passage (`Notes_11_08_2025-v2.tex`, lines 1312–1315, 1461–1468, and 1501–1508, `arXiv:2508.08157v1`)**: The proof of Lemma 4.2 in the
  source assumes an optimal Monge transport map $\mathcal{S}_0$, and Section 4.2 passes to the
  mean-field consensus limit via $d_\infty(g_s, g_s^N) \to 0$ for equal-weight empirical measures
  $g_s^N$ (which holds for atomless measures on intervals/balls, whereas general atomic measures in
  $\mathcal{P}_\infty(\mathbb{R}^d)$ with irrational weights only admit $W_p$ empirical
  approximation for $1 \le p < \infty$). In Lean, Lemma 4.2 and Lemma 4.3 are proved for arbitrary
  compactly supported probability measures using Kantorovich optimal couplings without atomlessness
  assumptions, Section 4.2's $(W_\infty, \ell^\infty)$ convergence and diameter convergence are
  formalized in `MeanFieldLimit.lean`, and Theorem 1.5's unconditional consensus decay on all of
  $C([-\tau_2, 0]; \mathcal{P}_\infty(\mathbb{R}^d))$ is proved in `MeanFieldConsensus.lean` by
  combining path-space $W_1$ empirical approximation with $W_1$ Wasserstein stability and Markov
  support-ball proximity (`PathApprox.lean`).
