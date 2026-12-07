# Formalization of *When do World Models Successfully Learn Dynamical Systems?*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and proofs from
Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten,
and Hanno Gottschalk, *When do World Models Successfully Learn Dynamical Systems?*
([`arXiv:2507.04898v2`](https://arxiv.org/abs/2507.04898v2)).

All formalized statements and proofs are verified in namespace `Papers.arxiv_2507_04898` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Content

This formalization covers all theoretical definitions, lemmas, theorems, and constructive proofs in
Section 3 (`Theoretical_Foundations.tex`) and Appendices A, B, D, and E (`A_1.tex`–`A_4.tex`) of
`arXiv:2507.04898v2`, together with concrete non-vacuity witnesses on intended-domain dynamical
systems and neural-network hypothesis spaces. Empirical experiments, PDE dataset generation tables,
neural-network training hyperparameters, and computational timing benchmarks in Sections 4–5 and
Appendices C and F–L are outside the theorem scope of this formalization.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2507_04898.lean`](Papers/arxiv_2507_04898/) | Public umbrella module re-exporting all formalization leaves |
| [`DynamicalSystem.lean`](Papers/arxiv_2507_04898/DynamicalSystem.lean) | Compact smooth boundary-tangential ODE flows, measurement sequences, Definition 1, counterexample to Lemma 2, and repaired continuous/uniform-observability reconstruction |
| [`LinearObservability.lean`](Papers/arxiv_2507_04898/LinearObservability.lean) | Kalman observability rank condition, complexified Popov–Belevitch–Hautus criterion (Theorem 3), and continuous-time observability Gramian reconstruction (Appendix B) |
| [`NonlinearControl.lean`](Papers/arxiv_2507_04898/NonlinearControl.lean) | Iterated Lie derivatives, differential observability subspace, and Hermann–Krener local weak observability (Appendix B, Theorem 7) |
| [`LatticePDE.lean`](Papers/arxiv_2507_04898/LatticePDE.lean) | Periodic 2D lattice heat and first-order wave operators, square-patch averaging tokenizers, and unobservability for constant conductivity (Theorem 6; Appendices A and E) |
| [`AdversarialTraining.lean`](Papers/arxiv_2507_04898/AdversarialTraining.lean) | Cauchy–Schwarz dual norm representation and variational min-max empirical risk formulation (Appendix D) |
| [`PushforwardDensity.lean`](Papers/arxiv_2507_04898/PushforwardDensity.lean) | Lipschitz flow Jacobian estimates and Radon–Nikodym `L^\infty` bounds for backward-flow pushforward measures (Appendix A, proof of Theorem 5) |
| [`NeuralNetworkApprox.lean`](Papers/arxiv_2507_04898/NeuralNetworkApprox.lean) | Vector-valued shallow `Real.tanh` networks on compact parameter cubes, state/parameter Lipschitz bounds, and compact sequence universal approximation |
| [`OperatorLearning.lean`](Papers/arxiv_2507_04898/OperatorLearning.lean) | Population and empirical risks, ERM error decomposition, PAC-learning of `g` and `G` (Theorem 4), and autoregressive PAC-learning of `S_\Delta` (Theorem 5) |
| [`ErgodicLearning.lean`](Papers/arxiv_2507_04898/ErgodicLearning.lean) | Single-trajectory (`N = 1, T \to \infty`) Birkhoff ergodic PAC-learning counterpart for invariant ergodic flows (Section 3 and Appendix A) |

## Source-to-Lean Correspondence

| Source item (`file:line`) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1 (`Theoretical_Foundations.tex:28-41`) | `Papers.arxiv_2507_04898.observabilityGrid`, `IsIndistinguishableOn`, `indistinguishableSet`, `IsObservable`, `IsAutoregressiveDynamics` | Compact smooth domain `IsCompactSmoothDomain X ν`, `L`-Lipschitz boundary-tangential vector field `f`, continuous output `h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, positive step `Δ > 0`, integer grid horizon `M > 0` (`T = M * Δ`) and history length `k ≥ 1` | Defines discrete grid `\Gamma_T`, indistinguishable set `\mathcal{I}(x_0)`, pointwise observability `(i)`, and latent autoregressive dynamics `g : \mathcal{Y}^k \to \mathcal{Y}` satisfying `g(y_{\mathrm{seq}}(t)) = y(t + \Delta)` `(ii)` | Canonical `EuclideanSpace ℝ (Fin n)`, global Lipschitz ODE flow `TauCeti.Analysis.ODE.GlobalSolution`, `Set.MapsTo` | Exact grid `\Gamma_T = \{j \Delta \mid j \Delta \le T\}` and history indexing `t - (k - 1 - j)\Delta`; joint witness on `closedBall 0 1` | `FAITHFUL` |
| Lemma 2 (`Theoretical_Foundations.tex:50-59`) | `Papers.arxiv_2507_04898.lemmaRecon_counterexample`, `exists_continuous_autoregressiveDynamics_of_reconstruct`, `exists_autoregressiveDynamics_of_uniformObservable`, `exists_globalContinuous_autoregressive_of_uniformObservable` | Counterexample uses `counterexampleDomain = closedBall 0 1` in `\mathbb{R}^2`, `counterexampleField`, and `counterexampleOutput`; amended theorems assume either a continuous reconstruction map `G` on `(h(X))^k` or uniform `(k, \Delta)` observability on `X` | Disproves pointwise observability implying fixed-`(k, \Delta)` autoregressive dynamics (`lemmaRecon_counterexample`); proves existence of continuous autoregressive `g = h \circ S_\Delta \circ G` and global Tietze extension when uniform `(k, \Delta)` observability holds | `Homeomorph.homeoOfEquivCompactToT2`, `ContinuousMap.exists_extension` on `EuclideanSpace ℝ (Fin m)` | Genuine `\mathbb{R}^2` rotational flow witness; exact hypotheses matching the paper; amended hypotheses isolated in dedicated theorems | `REPAIRED (see Formalization Notes)` |
| Theorem 3 (`Theoretical_Foundations.tex:171-192`) | `Papers.arxiv_2507_04898.linearObservability_tfae`, `exists_real_eigenvector_test_counterexample`, `isLinearContObservable_iff_isObservable`, `isLinearDiscObservable_iff_isObservable` | Linear system `\dot{x} = A x`, `y = H x` with `A : Matrix (Fin n) (Fin n) ℝ`, `H : Matrix (Fin m) (Fin n) ℝ`, and non-resonant step `\Delta > 0` (`\operatorname{Im}(\lambda_i - \lambda_j)\Delta \notin 2\pi\mathbb{Z}\setminus\{0\}`) for discrete sampling | Four-way `List.TFAE` equivalence between continuous-time observability, discrete-time sampled observability, full Kalman observability matrix rank `n`, and the complexified Popov–Belevitch–Hautus eigenvector test (`H v \ne 0` for all complex eigenvectors `v` of `A`) | `Matrix.observabilityMatrix`, `Matrix.IsObservable`, `NormedSpace.exp` (`TauCeti.Analysis.Normed.Algebra.MatrixExponential`) | `2 \times 2` rotation counterexample shows real eigenvectors alone are insufficient; full `Fin 2` observable/unobservable witnesses included | `REPAIRED (see Formalization Notes)` |
| Appendix B, Observability Gramian & Reconstruction (`A_2.tex:3-21`) | `Papers.arxiv_2507_04898.linearOutputMap`, `observabilityGramian`, `posDef_observabilityGramian_of_isObservable`, `isUnit_observabilityGramian_of_isObservable`, `linearInverseOutput`, `linearContReconstruction`, `linearContReconstruction_linearOutputMap_eq` | Linear system `(A, H)`, horizon `\tilde{T} > 0`, and algebraic observability `Matrix.IsObservable A H` | Proves positive definiteness and invertibility of `Q(\tilde{T}) = \int_0^{\tilde{T}} e^{A^\top s} H^\top H e^{A s}\,ds` and exact reconstruction `G(H(x_0))(t) = e^{A t} x_0` | `Matrix.weightedControllabilityGramian` (`PaperLib.Optimization.Control.Controllability.ContinuousGramian`), Bochner interval integral | Exact duality with controllability Gramian; guarded invertibility via `Matrix.PosDef.isUnit` | `FAITHFUL` |
| Theorem 7 (Appendix B, `A_2.tex:24-61`) | `Papers.arxiv_2507_04898.lieDeriv`, `iteratedLieDeriv`, `obsSpan`, `diffObsSubspace`, `IsWeaklyObservableAt`, `isWeaklyObservableAt_of_finrank_diffObsSubspace`, `open_dense_finrank_diffObsSubspace_of_weaklyObservable`, `not_finrank_diffObsSubspace_of_weaklyObservable_witness` | Real-analytic vector field `f` and output map `h` (`ContDiff ℝ ω` on open set `U \subseteq EuclideanSpace ℝ (Fin n)`) | Proves pointwise sufficiency (`\dim \mathrm{d}\mathcal{G}(x_0) = n \implies` weakly observable at `x_0`) via inverse/constant-rank theorem and open-dense necessity (`\dim \mathrm{d}\mathcal{G}(x) = n` on an open dense subset of `U`) for analytic systems; disproves pointwise necessity at degenerate zeros | `PaperLib.Analysis.ODE.AnalyticSystem`, `PaperLib.Analysis.Analytic.ZeroSet`, `TauCeti.Analysis.Calculus.ConstantRank` | 1D witness `f(x) = \sin(\pi x)`, `h(x) = x^3` at `x_0 = 0` disproves pointwise necessity while verifying global observability | `REPAIRED (see Formalization Notes)` |
| Theorem 4 (`Theoretical_Foundations.tex:213-234`; Appendix A, `A_1.tex:1-45`) | `Papers.arxiv_2507_04898.popLossG`, `popLossRecon`, `empLossG`, `empLossRecon`, `IsERMOn`, `exists_isERMOn_empLossG`, `error_decomp_of_isERMOn_le`, `pac_learn_autoregressiveMap`, `pac_learn_reconstructionMap` | Compact smooth tangential domain `X \ne \emptyset`, probability measure `\mu` supported on `X`, continuous autoregressive map `g` (resp. reconstruction map `G`) on `trajHistoryMap '' X`, `k \ge 1`, `\Delta > 0`, `M_{\mathrm{steps}} > k`, tolerances `\varepsilon, \delta > 0` | Exists shallow `Real.tanh` network parameter cube `paramCube` of width `W` and bound `M \ge 0` and sample threshold `N_0` such that for all `N \ge N_0` and ERM estimators, `\mathbb{P}(\mathcal{L}_{g,T}(\hat{\eta}_{g,N,T}) \le \varepsilon) \ge 1 - \delta` (and analogously for `G`) | `ShallowNetwork.Params` (`PaperLib.Analysis.Approximation.ShallowNetwork`), `ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion_of_iid`, `Measure.infinitePi` | Combines Tietze extension + shallow `tanh` UAT (`\le \varepsilon/2`) with i.i.d. Uniform SLLN (`\le \varepsilon/4`) over compact parameter cubes | `FAITHFUL` |
| Theorem 5 (`Theoretical_Foundations.tex:236-248`; Appendix A, `A_1.tex:49-113`) | `Papers.arxiv_2507_04898.operatorRisk`, `operatorRisk_le_three_mul_add`, `integral_comp_flow_neg_le_of_continuousOn`, `pac_learn_autoregressiveOperator`, `operatorLearningWitness_joint` | Same setting as Theorem 4 together with continuous reconstruction `G` and positive continuous density `0 < \kappa_{\min} \le f_\mu(x) \le \kappa_{\max}` on `X` (`d\mu = f_\mu\,dx`), tolerances `\varepsilon, \delta > 0` | Exists hypothesis spaces `\mathcal{H}_g, \mathcal{H}_G` and thresholds `N_g, N_G` such that for `N \ge \max(N_g, N_G)` and ERM estimators, `\mathbb{P}(\mathcal{L}_S(\hat{\eta}_g, \hat{\eta}_G) \le \varepsilon) \ge 1 - \delta` | `FedererArea` (`PaperLib.MeasureTheory.Covering.ApproximateDiff.FedererArea`), `QuasiInvariantMap`, `stateLipschitzConst` | Uses Rademacher + Federer area formula for `\|d(S_\Delta^{-k})_*\mu / d\mu\|_\infty` and union bound; jointly inhabited on `Fin 1` (`operatorLearningWitness_joint`) | `FAITHFUL` |
| Ergodic single-trajectory PAC remark (`Theoretical_Foundations.tex:250`; Appendix A, `A_1.tex:47`) | `Papers.arxiv_2507_04898.ergEmpLossG`, `ergPopLossG`, `ae_uniform_tendsto_ergEmpLossG`, `pac_single_trajectory_ergodic_g`, `pac_single_trajectory_ergodic_recon`, `autoreg_pac_single_trajectory_ergodic`, `witness_circleRot_single_trajectory_autoreg_pac` | Ergodic probability-measure-preserving time-`\Delta` flow `Ergodic (timeStepFlow f hf \Delta) \mu` on compact smooth domain `X \ne \emptyset`, continuous `g` and `G`, tolerances `\varepsilon, \delta > 0` | Replaces multi-trajectory sample limit `N \to \infty` with single-trajectory (`N = 1`) time horizon `T \to \infty` via Birkhoff's ergodic theorem, yielding single-trajectory PAC learnability of `g`, `G`, and `S_\Delta` | `Ergodic.ae_tendsto_bochner_birkhoffAverage_integral` (`PaperLib.Dynamics.Birkhoff.BochnerErgodic`), `birkhoffAverage` | Invariance `(S_\Delta)_* \mu = \mu` gives Radon–Nikodym constant `1`; jointly inhabited by irrational circle rotation on `\mathbb{R}^2` | `FAITHFUL` |
| Theorem 6 (`Theoretical_Foundations.tex:252-298`; Appendix A, `A_1.tex:115-121`; Appendix E, `A_4.tex:4-49`) | `Papers.arxiv_2507_04898.latticeLaplacian`, `waveMatrix`, `patchAvgMatrix`, `wavePatchAvgMatrix`, `cosMode`, `heat_const_not_observable`, `wave_const_not_observable`, `wave_sin_proof_step_counterexample`, `heat_wave_const_witness_two_two` | Periodic `N \times N` grid with `N = q \cdot m_{\mathrm{side}}`, patch side `q \ge 2`, `m_{\mathrm{side}} \ge 1`, and spatially constant conductivity `a(\xi) \equiv c` | Proves neither the discretized lattice heat system `(A_h, h_{\mathrm{patch}})` nor the first-order lattice wave system `(A_w, h_{w,\mathrm{patch}})` is linearly observable | `Matrix.isObservable_real_iff_pbh` (`PaperLib.Optimization.Control.Controllability.Hautus`), `Fin N \times Fin N \simeq Fin (N * N)` | Uses cosine mode `\cos(2\pi i/q)` (nonvanishing even for `q = 2` and generalized eigenvectors of `A_w` when `c = 0`), repairing the appendix sine ansatz (`Formalization Notes`) | `REPAIRED (see Formalization Notes)` |
| Appendix D, Autoregressive Training with GANs (`A_3.tex:1-30`) | `Papers.arxiv_2507_04898.norm_eq_iSup_sphere`, `advRiskG`, `advVariationalObj`, `adversarialMaximizer`, `advRiskG_eq_iSup_advVariationalObj`, `empAdvVariationalObj`, `integral_empAdvVariationalObj_eq`, `iSup_advVariationalObj_nonobs_lt_advRiskG` | Compact smooth tangential domain `X`, probability measure `\mu`, continuous autoregressive map `g` on `(h(X))^k` (observability), horizon `T = M \Delta` with `M > k` | Proves `\mathcal{L}^v_{g,T}(\eta_g) = \sup_{\|v_g\| \le 1} \mathcal{J}(v_g, \eta_g)` attained at the normalized residual critic `v_g^* = \mathrm{norm}(\eta_g - g)`, and unbiasedness of the empirical min-max objective | Cauchy–Schwarz dual norm on `EuclideanSpace ℝ (Fin m)`, product measure `Measure.prod` | Explicitly imposes `\|v_g(\cdot)\| \le 1` (proving unboundedness otherwise in `advVariationalObj_unbounded_of_no_norm_bound`) and exhibits strict gap without observability (`Formalization Notes`) | `REPAIRED (see Formalization Notes)` |

## Formalization Notes

The notes below record mathematical discrepancies and omitted hypotheses identified in the compiled
source of Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias
Breiten, and Hanno Gottschalk, *When do World Models Successfully Learn Dynamical Systems?*
([`arXiv:2507.04898v2`](https://arxiv.org/abs/2507.04898v2)), together with compiling counterexamples
and amended formulations in `Papers.arxiv_2507_04898`.

### 1. Pointwise Observability Does Not Imply Fixed-`(k, Δ)` Autoregressive Dynamics (Lemma 2)

- **Source location**: `Content/Theoretical_Foundations.tex`, Section 3.1, Lemma 2 (lines 50–59),
  referencing Definition 1 (lines 28–41), in `arXiv:2507.04898v2`.
- **Note**: Definition 1(i) defines `(f, h)` to be observable if for every `x_0 \in \mathcal{X}`
  there exist state-dependent `\Delta(x_0), T(x_0) > 0` such that `\mathcal{I}(x_0) = \{x_0\}`.
  Lemma 2 then asserts that Definition 1(i) implies the existence of an autoregressive latent
  dynamics `g : \mathcal{Y}^k \to \mathcal{Y}` with a single global history length `k` and uniform
  step `\Delta`, invoking a continuous reconstruction map `G : \mathcal{Y}^k \to \mathcal{X}`
  that is not guaranteed by Definition 1(i).
- **Counterexample**: In [`DynamicalSystem.lean`](Papers/arxiv_2507_04898/DynamicalSystem.lean),
  `Papers.arxiv_2507_04898.lemmaRecon_counterexample` constructs the globally Lipschitz,
  boundary-tangential planar flow
  `f(x_1, x_2) = (\Vert x\Vert^2 / (1 + \Vert x\Vert^2))(-x_2, x_1)` on the closed unit disk
  `\mathcal{X} = \overline{B(0, 1)} \subset \mathbb{R}^2` with continuous output
  `h(x_1, x_2) = (\Vert x\Vert, \max(0, x_1))`. Every initial state `x_0 \in \mathcal{X}` is
  distinguished on a state-dependent grid (`isObservable_counterexample`), yet for every fixed
  `k \ge 1` and `\Delta > 0`, states at sufficiently small radius `r > 0` have angular step
  `\omega(r)\Delta \le \pi / (8k)` and remain in the left half-plane `x_1 \le 0` over `k` steps,
  producing identical histories `y_{\mathrm{seq}}(0; x_1) = y_{\mathrm{seq}}(0; x_2)` with
  distinct next-step outputs (`not_exists_autoregressive_counterexample`).
- **Formalization**: Assuming either a continuous reconstruction map `G` on `(h(\mathcal{X}))^k`
  (`exists_continuous_autoregressiveDynamics_of_reconstruct`) or uniform `(k, \Delta)`
  observability across `\mathcal{X}` (`exists_autoregressiveDynamics_of_uniformObservable` and
  `exists_globalContinuous_autoregressive_of_uniformObservable`) yields a continuous autoregressive
  dynamics `g` on `(h(\mathcal{X}))^k` and its global continuous extension.

### 2. Real vs. Complex Eigenvectors in the Popov–Belevitch–Hautus Test (Theorem 3)

- **Source location**: `Content/Theoretical_Foundations.tex`, Section 3.1, Theorem 3(iii)
  (lines 183–189) in `arXiv:2507.04898v2`.
- **Note**: For real matrices `A \in \mathbb{R}^{n \times n}` and
  `h \in \mathbb{R}^{m \times n}`, Theorem 3(iii) states that linear observability is equivalent to
  `h v \ne 0` for all eigenvectors `v` of `A`. If eigenvectors are restricted to `\mathbb{R}^n`,
  a real matrix with purely complex eigenvalues has no real eigenvectors at all, making the
  condition vacuously true even when `h = 0`.
- **Counterexample**: In [`LinearObservability.lean`](Papers/arxiv_2507_04898/LinearObservability.lean),
  `Papers.arxiv_2507_04898.exists_real_eigenvector_test_counterexample` exhibits the `2 \times 2`
  rotation generator `A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` with `h = 0`, which has
  zero real eigenvectors (`h v \ne 0` holds vacuously over `\mathbb{R}^2`) while failing linear
  observability (`\operatorname{rank}\mathcal{O} = 0 < 2`).
- **Formalization**: Stating the Popov–Belevitch–Hautus test over complex eigenvectors
  `v \in \mathbb{C}^n` (`\operatorname{map}(\mathbb{C}) H \cdot v \ne 0` for all nonzero
  eigenvectors `v` of `\operatorname{map}(\mathbb{C}) A`) yields the exact four-way equivalence
  `linearObservability_tfae`.

### 3. Pointwise vs. Open-Dense Necessity in Nonlinear Analytic Observability (Appendix B, Theorem 7)

- **Source location**: `Content/Appendix/A_2.tex`, Appendix B, Theorem 7 (lines 48–55) in
  `arXiv:2507.04898v2`.
- **Note**: Theorem 7 in Appendix B states that an analytic system is weakly observable at `x_0` if
  and only if `\dim(\mathrm{d}\mathcal{G}(x_0)) = n`. While `\dim(\mathrm{d}\mathcal{G}(x_0)) = n`
  is sufficient for local weak observability at `x_0`, necessity holds only on an open dense
  subset of the state space (Hermann–Krener theorem), not at every individual point.
- **Counterexample**: In [`NonlinearControl.lean`](Papers/arxiv_2507_04898/NonlinearControl.lean),
  `Papers.arxiv_2507_04898.not_finrank_diffObsSubspace_of_weaklyObservable_witness` takes
  `f(x) = \sin(\pi x)` and `h(x) = x^3` on `\mathbb{R}` (`[-1, 1]`). Because `x \mapsto x^3` is
  globally injective, the system is weakly observable at `x_0 = 0`, yet every iterated Lie
  derivative has vanishing derivative at `x_0 = 0`, giving `\dim(\mathrm{d}\mathcal{G}(0)) = 0 < 1`.
- **Formalization**: `isWeaklyObservableAt_of_finrank_diffObsSubspace` proves pointwise sufficiency
  `\dim(\mathrm{d}\mathcal{G}(x_0)) = n \implies \mathrm{IsWeaklyObservableAt}\ f\ h\ x_0`, and
  `open_dense_finrank_diffObsSubspace_of_weaklyObservable` proves that weak observability on an
  open connected set `U` implies `\dim(\mathrm{d}\mathcal{G}(x)) = n` on an open dense subset of `U`.

### 4. Sine-Mode Proof Step and Zero-Conductivity Wave Eigenvector in Theorem 6 (Appendix A)

- **Source location**: `Content/Theoretical_Foundations.tex`, Theorem 6 (lines 295–298) and
  Appendix A (`Content/Appendix/A_1.tex`, lines 115–121) in `arXiv:2507.04898v2`.
- **Note**: The appendix proof selects sine modes `\sin(\omega \cdot \xi)` with
  `\omega_1 = 2\pi l q \delta / L` (period `q` grid steps) to exhibit an eigenvector annihilated by
  patch averaging, and forms wave eigenvectors `(\sin(\omega \cdot \xi), \lambda(\omega)\sin(\omega \cdot \xi))`.
  When `q = 2` (minimal nontrivial patch side `\sqrt{\kappa} = 2`), `\sin(\pi i) = 0` identically
  at every lattice site (`sinMode = 0`, not a nonzero eigenvector); furthermore, when `a \equiv 0`,
  `A_w = \begin{pmatrix} 0 & I \\ 0 & 0 \end{pmatrix}` has eigenvalue `0` with geometric
  eigenvectors `(u, 0)` rather than `(u, \lambda u)` with `\lambda \ne 0`.
- **Counterexample**: In [`LatticePDE.lean`](Papers/arxiv_2507_04898/LatticePDE.lean),
  `Papers.arxiv_2507_04898.wave_sin_proof_step_counterexample` proves both `sinMode = 0` for
  `q = 2` and that `(u, 0)` is not an eigenvector of `A_w` for `q = 3` when `a \equiv 1`
  (`A_h u = \lambda u` with `\lambda \ne 0`).
- **Formalization**: Using the cosine mode `cosMode (i, j) = \cos(2\pi i / q)` (which is nonzero at
  `(0, j)` for all `q \ge 2` and averages to zero over every `q \times q` patch) together with the
  complex eigenvector `(cosMode, \mu \, cosMode)` where `\mu^2 = \lambda(\omega)` establishes
  `heat_const_not_observable` and `wave_const_not_observable` via the complex PBH criterion for all
  `q \ge 2` and all constant conductivities `a(\xi) \equiv c \in \mathbb{R}`.

### 5. Norm Constraint and Index-Set Offsets in Adversarial Training (Appendix D)

- **Source location**: `Content/Appendix/A_3.tex`, Appendix D (Autoregressive Training with GANs,
  lines 10, 19–20) in `arXiv:2507.04898v2`.
- **Note**:
  1. Line 10 writes `\sup_{v_g : \mathcal{Y}^{\times k} \to \mathbb{R}^m} \mathbb{E}[v_g(y_{\mathrm{seq}}) \cdot (\eta_g(y_{\mathrm{seq}}) - y(t+\Delta))]`
     without repeating the unit-norm constraint `\Vert v_g(\cdot)\Vert \le 1` from lines 9 and 13;
     without a norm bound, scaling `v_g` diverges to `+\infty` whenever the risk is positive.
  2. Line 19 sums over `\Gamma_T \setminus (\Gamma_{k\Delta} \cup \{T\})` (cardinality `T/\Delta - k - 1`)
     while dividing by `N(T/\Delta - k)`, and line 20 omits the sample superscript `(j)` on `x_0`
     in the second inner product.
- **Counterexample**: In [`AdversarialTraining.lean`](Papers/arxiv_2507_04898/AdversarialTraining.lean),
  `Papers.arxiv_2507_04898.advVariationalObj_unbounded_of_no_norm_bound` proves unboundedness of
  the unconstrained supremum whenever `advRiskG > 0`, and
  `iSup_advVariationalObj_nonobs_lt_advRiskG` shows that without observability (existence of `g`),
  continuous critics `v_g` on `\mathcal{Y}^k` strictly underestimate `\mathcal{L}^v_{g,T}`.
- **Formalization**: Restricting critics to `\Vert v_g(y)\Vert \le 1` yields the exact variational
  identity `advRiskG_eq_iSup_advVariationalObj`, and summing over
  `advTimeGrid` (`\Gamma_T \setminus (\Gamma_{\Delta(k-1)} \cup \{T\})`, cardinality `T/\Delta - k`)
  with sample index `x_0^{(j)}` yields exact unbiasedness `integral_empAdvVariationalObj_eq`.

## Source & Attribution

- **Title**: *When do World Models Successfully Learn Dynamical Systems?*
- **Author(s)**: Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk
- **Copyright**: Copyright © 2025 Edmund Ross, Claudia Drygala, Leonhard Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04898v2 (`arXiv:2507.04898v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
