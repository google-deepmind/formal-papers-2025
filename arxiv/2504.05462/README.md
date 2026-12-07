# Quantum Mechanics and Neural Networks (`arXiv:2504.05462v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Ferko and James Halverson, *"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source of Christian Ferko and James Halverson, *"Quantum Mechanics and Neural Networks"*, `arXiv:2504.05462v1` (`main.tex`).

### 1. Section 3.2, Proposition 3.1 (`main.tex`, line 659): Non-Constancy Hypothesis Required for Single-Point Non-Analyticity

- **Source statement**: Proposition 3.1 states that any NN-QM achieving reflection positivity via parameter splitting at every point $a \in \mathbb{R}$ cannot have an architecture $\phi_\theta(t)$ that is a real-analytic function of $t$ at any point in its domain (with convergent Taylor series on $|t - a_0| < R$, eq. 3.18).
- **Note**: If $\phi_\theta(t) = c(\theta_0)$ is constant in time, then parameter-splitting decoupling and involutive parameter absorption hold about every reference time $a \in \mathbb{R}$, while $t \mapsto \phi_\theta(t)$ is real-analytic everywhere on $\mathbb{R}$ (in step (a) at line 678, independence on both sides of $t = a$ is compatible with parameter absorption whenever $\phi_\theta(a - s) = \phi_\theta(a + s)$). Moreover, per lines 654 and 673, parameter splitting about each time $a \in \mathbb{R}$ allows an $a$-dependent coordinate decomposition $e_a : \Theta \simeq \Theta_0 \times \Theta_1 \times \Theta_1$ and involution $\tau_a : \Theta_1 \to \Theta_1$ (`HasParameterSplittingAtAllTimes`), so that non-constant nowhere-differentiable processes can genuinely satisfy splitting at all times.
- **Lean counterexample, consistency witness & repair** (`Papers/arxiv_2504_05462/ParameterSplitting.lean`):
  - `constGaussianNN` defines a canonical NN-QM with $\phi_{(\theta_0, \theta_+, \theta_-)}(t) \equiv 1$ (`constGaussianNN_arch`, `isNNQM_constGaussianNN`) that satisfies reflection positivity about every reference time (`isReflectionPositive_constGaussianNN_shift`), time-indexed parameter splitting across all $a \in \mathbb{R}$ (`hasParameterSplittingAtAllTimes_constGaussianNN`), and real-analyticity everywhere (`analyticAt_constGaussianNN`).
  - `rademacherNN` and `rademacherSplitEquiv` verify that `HasParameterSplittingAtAllTimes` is satisfied by non-constant nowhere-differentiable processes: `rademacherProcess` admits the $a$-dependent splitting $e_a(\omega) = (\omega(a), s \mapsto \omega(a + s), s \mapsto \omega(a - s))$ ($s > 0$) with $\tau_a = \mathrm{id}$ at every $a \in \mathbb{R}$ (`hasParameterSplittingAt_rademacherNN`, `hasParameterSplittingAtAllTimes_rademacherNN`) while remaining non-constant in $t$ both pathwise and in its two-point Schwinger functions (`rademacherNN_nonconstant_and_not_analyticOnNhd_Ioo`).
  - `hasParameterSplittingAt_deriv_eq_zero_of_analyticAt` proves $\frac{d}{dt}\phi_\theta(t)\big|_{t = a} = 0$ at any analyticity point $a$ admitting parameter splitting, and `hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo` (with contrapositive `not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes`) proves the sharp single-point-neighborhood statement: if `HasParameterSplittingAtAllTimes` holds and every sample path $t \mapsto \phi_\theta(t)$ is real-analytic on $(a_0 - R, a_0 + R)$ for some single point $a_0 \in \mathbb{R}$ and radius $R > 0$, then $\phi_\theta(t)$ is constant on $(a_0 - R, a_0 + R)$ and, by inductively applying decoupling and involutive $\tau_b$-absorption at $b = a_0 \pm L/2$, satisfies $\phi_\theta(t_1) = \phi_\theta(t_2)$ for all $t_1, t_2 \in \mathbb{R}$.

### 2. Section 4.1, Proposition 4.1 (`main.tex`, line 804): Independence or Joint Reflection Positivity Required for Linear Combinations

- **Source statement**: Proposition 4.1 states that any linear combination $z_t = \sum_i c_i x_t^{(i)}$ of reflection-positive stochastic processes $x_t^{(i)}$ is reflection positive, without assuming independence or joint reflection positivity across the summands.
- **Note**: Reflection positivity is a property of the joint finite-dimensional distributions of a process, not of its marginal distributions alone. When two reflection-positive processes are coupled on a common probability space, their linear combination $X_t + Y_t$ need not be reflection positive. Taking $X_t = \xi_t$ to be a standard Rademacher process on $\mathbb{R}$ and $Y_t = -\xi_{t + 1}$ to be its negated time-1 shift, both $X_t$ and $Y_t$ are stationary, time-symmetric, Euclidean-invariant, mixing, tempered, Markov, and reflection positive, whereas $Z_t = X_t + Y_t = \xi_t - \xi_{t+1}$ fails reflection positivity: evaluating at the single positive time $t_1 = 1/2$ with $F(z_1) = z_1$ gives $-t_1 = -1/2$ and $\langle Z_{1/2} Z_{-1/2} \rangle = \langle (\xi_{1/2} - \xi_{3/2})(\xi_{-1/2} - \xi_{1/2}) \rangle = -\langle \xi_{1/2}^2 \rangle = -1 < 0$.
- **Lean counterexample & repair** (`Papers/arxiv_2504_05462/DeepNNQM.lean`):
  - `rademacher_sub_shifted_not_isReflectionPositive` constructs `X := rademacherProcess` and `Y := fun t ω ↦ -rademacherProcess (t + 1) ω` on `rademacherPathMeasure`, proves both satisfy `IsTemperedSchwinger`, `IsEuclideanInvariant`, `IsMixing`, `IsMarkovProcess`, and `IsReflectionPositive`, and proves `¬ IsReflectionPositive (fun t ω ↦ 1 * X t ω + 1 * Y t ω) rademacherPathMeasure`.
  - `IsJointReflectionPositive.linearCombination`, `IsReflectionPositive.linearCombination_of_indepFun`, `IsReflectionPositive.linearCombination_prod`, and `IsMQM.linearCombination` prove that linear combinations preserve reflection positivity (and `IsMQM`) once joint reflection positivity (`IsJointReflectionPositive`) or mutual independence (`iIndepFun`) is assumed.

### 3. Appendix A, Eq. (A.10) (`main.tex`, line 1458): Sign in First-Argument Derivative of the Free Euclidean Propagator

- **Source statement**: In the derivation of the discrete Euclidean path-integral commutation relation $[\hat{x}, \hat{p}] = \hbar$, eq. (A.10) states
  $$-x_j \frac{x_{j+1} - x_j}{\Delta t} K(x_j, x_{j+1}; \Delta t) = +\hbar x_j \frac{\partial}{\partial x_j} K(x_j, x_{j+1}; \Delta t).$$
- **Note**: For the free Euclidean propagator $K(x_j, x_{j+1}; \Delta t) = \sqrt{\frac{1}{2\pi \hbar \Delta t}} \exp\!\left(-\frac{(x_{j+1} - x_j)^2}{2\hbar \Delta t}\right)$ (setting $m = 1$ as in eq. (A.4)), differentiating with respect to the first argument $x_j$ gives
  $$\frac{\partial}{\partial x_j} K(x_j, x_{j+1}; \Delta t) = +\frac{x_{j+1} - x_j}{\hbar \Delta t} K(x_j, x_{j+1}; \Delta t),$$
  so multiplying by $-\hbar x_j$ yields
  $$-x_j \frac{x_{j+1} - x_j}{\Delta t} K(x_j, x_{j+1}; \Delta t) = -\hbar x_j \frac{\partial}{\partial x_j} K(x_j, x_{j+1}; \Delta t),$$
  with a minus sign on the right-hand side. In eq. (A.11), the complementary factor $K(x_{j-1}, x_j; \Delta t)$ contributes $+\hbar x_j \frac{\partial}{\partial x_j} K(x_{j-1}, x_j; \Delta t)$, so the two boundary-derivative terms cancel in the product rule and the final commutator identity $[\hat{x}, \hat{p}] = \hbar$ in eq. (A.14) holds as stated.
- **Lean counterexample & repair** (`Papers/arxiv_2504_05462/PathIntegralCommutator.lean`):
  - `velocityInsertion_fst_repaired` proves the exact identity $-x_j \frac{x_{j+1} - x_j}{\Delta t} K(x_j, x_{j+1}; \Delta t) = -\hbar x_j \partial_{x_j} K(x_j, x_{j+1}; \Delta t)$.
  - `erratum_velocityInsertion_fst_ne` and `erratum_velocityInsertion_fst_counterexample` prove that the unguarded eq. (A.10) fails whenever $\hbar > 0$, $\Delta t_2 > 0$, $x_j \neq 0$, and $x_{j+1} \neq x_j$ (explicitly at $\hbar = 1, \Delta t_2 = 1, x_j = 1, x_{j+1} = 0$).
  - `discretePathIntegralCommutator_eq` and `commutator_freePropagator_pos` verify that the full $N$-step discrete path-integral commutator evaluates to `ħ * freePropagator ħ (t (Fin.last N) - t 0) x_a x_b` ($\hbar K(x_b, t_b; x_a, t_a) > 0$).

## Source & Attribution

- **Title**: *Quantum Mechanics and Neural Networks*
- **Author(s)**: Christian Ferko, James Halverson
- **Copyright**: Copyright © 2025 Christian Ferko, James Halverson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05462 (`arXiv:2504.05462v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem in `Papers/arxiv_2504_05462.lean` and `Papers/arxiv_2504_05462/*.lean` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2504_05462`.
- **Conjectures & Conditional Results**: Section 5 Conjecture 1 (characterization of reflection-positive processes via deep neural networks applied to symmetric Markov processes) is stated as an explicit `Prop` hypothesis `DeepNNQMCompletenessConjecture` in `Papers/arxiv_2504_05462/DeepNNQMArch.lean`.
- **Numerical Simulations**: Empirical Monte Carlo plots in Section 4.2.2 (Figure 3) are not executed numerically; instead, the exact benchmark architecture ($d = 3$ independent stationary Ornstein–Uhlenbeck inputs into a zero-bias `tanh` hidden layer of width $N = 10$, eqs. 4.37–4.39) is formalized analytically in `ouTanhNN_benchmark_three_ten` (`Papers/arxiv_2504_05462/DeepOU.lean`).
- **Formalization notes**: Three minor discrepancies in `arXiv:2504.05462v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-by-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sections 2.1–2.3 | `Papers/arxiv_2504_05462/Defs.lean` | Schwinger functions (`schwinger`), minimal quantum mechanical models (`IsMQM`), neural networks (`NeuralNetwork`, `IsNNSP`, `IsNNQM`), path-space universality (`isNNSP_of_measurable`, `IsMQM.exists_isNNQM`), and the cosine network (`cosNeuralNetwork`). |
| Section 3.1 | `Papers/arxiv_2504_05462/OsterwalderSchrader.lean` | 1D Osterwalder–Schrader axioms `(E0)`–`(E4)` (`IsTemperedSchwinger`, `IsEuclideanInvariant`, `IsReflectionPositive`, `IsMixing`, `HasTwoPointClusterDecomposition`), `IsOSQuantumModel` (`OS-QM`), and non-reflection-positivity of `cosNeuralNetwork`. |
| Section 3.2 | `Papers/arxiv_2504_05462/ParameterSplitting.lean` | Parameter splitting (`ParameterSplitNN`), reflection positivity and time symmetry of split architectures, promoted reflection-positive networks (`promotedNN`), non-stationarity (`not_isStationary_promotedCosNN`), time-indexed splitting (`HasParameterSplittingAtAllTimes`) and single-point non-analyticity (Proposition 3.1, `hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo`, `not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes`, `constGaussianNN`, `rademacherNN`), and commutator vanishing for differentiable paths. |
| Section 3.3 | `Papers/arxiv_2504_05462/MarkovReflection.lean` | Markov property (`IsMarkovProcess`), Theorem 3.1 (`IsMarkovProcess.isReflectionPositive_of_isTimeSymmetric`), and the Rademacher process witness (`rademacherProcess`). |
| Sections 2.1 & 2.3 | `Papers/arxiv_2504_05462/KarhunenLoeve.lean` | Discrete Källén–Lehmann spectral measure (`discreteSpectralMeasure`) and the Kosambi–Karhunen–Loève theorem (Theorem 2.1, `kosambi_karhunen_loeve`, `IsMQM.kosambi_karhunen_loeve`). |
| Section 2.3 | `Papers/arxiv_2504_05462/KarhunenLoeveApprox.lean` | Finite-width and countable-width KKL neural networks (`kklTruncatedNN`, `kklCountableNN`), weak/characteristic-function convergence (`NN-QM` universal approximation), and KKL variance/MSE optimality (`kkl_captured_variance_le`, `kkl_mean_square_error_le`). |
| Section 4.1 (Part 1) | `Papers/arxiv_2504_05462/DeepNNQM.lean` | Schur product lemma (`posSemidef_schurProd`), Rademacher counterexample to unguarded linear combinations (`rademacher_sub_shifted_not_isReflectionPositive`), joint reflection positivity (`IsJointReflectionPositive`), independence closure (`IsJointReflectionPositive.of_iIndepFun`), and repaired linear-combination theorems (Proposition 4.1). |
| Section 4.1 (Part 2) & Section 5 | `Papers/arxiv_2504_05462/DeepNNQMArch.lean` | Proposition 4.2, Theorem 4.1, inductive multi-layer `DeepNNQM` (`DeepNNQM.isReflectionPositive`, `DeepNNQM.isEuclideanInvariant`), random-shift non-mixing witness (`not_isMixing_random_rademacher_shift`), non-Markov sum witness (`exists_markov_sum_not_isMarkovProcess`), and Conjecture 1 (`DeepNNQMCompletenessConjecture`). |
| Section 4.2.1 | `Papers/arxiv_2504_05462/OrnsteinUhlenbeck.lean` | Stationary Ornstein–Uhlenbeck process (`ouProcess`, `ouLaw`), full `OS-QM` verification (`isOSQuantumModel_ouProcess`), OU/SHO Hamiltonian dictionary (`ouHamiltonian_eq_shoHamiltonian`), Fokker–Planck similarity transform (`ouHamiltonian_eq_inv_sqrt_ouFokkerPlanck`), Hermite spectrum $E_n = \theta n$ (`ouHamiltonian_ouEigenfunction`), discrete commutator, momentum moments, and HUP saturation (`ou_hup_saturation`). |
| Section 4.2.2 | `Papers/arxiv_2504_05462/DeepOU.lean` | Zero-bias `tanh` architecture (`tanhNNArch`, `tanhNNWeightLaw`), random-weight `ouTanhNN` and `ouTanhNNProcess` (`isReflectionPositive_ouTanhNN`, `isEuclideanInvariant_ouTanhNN`, `isMQM_ouTanhNN`), the $d = 3, N = 10$ benchmark (`ouTanhNN_benchmark_three_ten`), and deterministic-weight networks (`ouTanhNNDeterministic_properties`). |
| Appendix A | `Papers/arxiv_2504_05462/PathIntegralCommutator.lean` | Discrete Euclidean path-integral commutation relation $[\hat{x}, \hat{p}] = \hbar$ (eqs. (A.1)–(A.17), `discretePathIntegralCommutator_eq`, `commutator_freePropagator_pos`), midpoint ordering, and smooth-path vanishing. |
