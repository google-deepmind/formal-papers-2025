# Feynman Formula for Discrete-time Quantum Walks (`arXiv:2510.12038v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Pierre Fouque, Tomoyuki Ichiba, and Ka Lok Lam, *"Feynman Formula for Discrete-time Quantum Walks"* (`arXiv:2510.12038v2`). All mathematical definitions, lemmas, propositions, theorems, and corollaries across Sections 2–5 and Appendix A are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero external pillars, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Feynman Formula for Discrete-time Quantum Walks*
- **Author(s)**: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok Lam
- **Copyright**: Copyright © 2025 Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok Lam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12038 (`arXiv:2510.12038v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version**: `arXiv:2510.12038v2` (compiled LaTeX source in `MAIN_AMS.tex` and included sections `Section1.tex`–`Section5.tex`, `Conclusion.tex`, and `Appendix1.tex`).
- **Axioms**: Every theorem in `Papers.arxiv_2510_12038` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical scope**:
  - **Section 2**: Hilbert-space quantum walk operators on $\ell^2(\mathbb{Z} \times \{\pm 1\}, \mathbb{C})$, concrete two-step example (`ex: QWex2` and `fig: quantum_walk_exmple`), Feynman-path series expansion (`lemma: Poisson-like_coefficients`), 4-state Markov additive model $(S_n, Z_n, X_n)$ (`defn: MA Model`), and Feynman formula (`thm: Feynman_Formula`) with canonical `Measure.infinitePi` realization.
  - **Section 3 & Appendix A**: Position marginals $\Xi_n$, probability-difference representation `(3.5)`, almost-sure ergodic limit $T_n/n \to 0$, modulo-4 transition kernel, tilted Fourier matrix $P_k$, spectral splitting into $2 \times 2$ blocks $A(k)$ and $B(k)$, eigenvectors and projector identities `(A.11)`/`(A.19)`, spectral integral decomposition `(3.10)`, Grimmett $2 \times 2$ unitary intertwining (`remark: Relation_with_Grimmet`), $B$-branch amplitude theorem (`thm: absence_of_A_j`), Konno density properties and normalization, stationary-phase and Weierstrass moment-method proof of `lemma: integral_asymptotics`, and ballistic weak limit (`thm: ballistic_limit_for_rotation`).
  - **Section 4**: Càdlàg Poisson and integrated telegraph processes, Skorokhod $D([0, \infty), \mathbb{R})$ scaling limits (`lemma: classical_scaling_limit`), hyperbolic quantum scaling limit (`thm: quantum_scaling_limit`), quantum transport / Dirac PDE system (`prop: 4.3`), phase-removed Boltzmann-like and velocity-rescaled systems, probability current conservation, $L^2$ norm conservation for $C_0 \cap L^2$ profiles, and explicit normalized Gaussian and $C_0$ exponential test witnesses. Note that classical separate partial derivatives $\partial_t \psi_\pm, \partial_y \psi_\pm$ in `(4.6)` use $f(\cdot, \pm 1) \in C^1(\mathbb{R})$ while the directional derivative along characteristics holds for all $f(\cdot, \pm 1) \in C_0(\mathbb{R})$ and $L^2$ conservation holds for all $f \in C_0 \cap L^2$.
  - **Section 5**:
    - **5.1 General unitary coins**: Gauge intertwining, Feynman formula, ballistic weak limit (`Corollary`), $(\phi, \beta)$-invariance (`Remark`), hyperbolic scaling limit (`Theorem`) for arbitrary real phases $(\eta, B, A) \in \mathbb{R}^3$ and $L^2$ conservation.
    - **5.2 Site-dependent coins**: Global-phase Feynman formula and scaling limit for continuous $V : \mathbb{R} \to \mathbb{R}$; site-dependent rotation angles $\Theta : \mathbb{Z} \to \mathbb{R}_{\ge 0}$ with conditional Poisson cylinder laws and canonical `Measure.infinitePi` realization (`thm: site_dependent_angle_coin`).
    - **5.3 Time-dependent coins**: Time-dependent general coins (reversed-index Feynman formula and canonical realization), scaling limit to time-reversed inhomogeneous càdlàg Poisson processes, and time- and site-dependent coins (reversed-index conditional Poisson Feynman formula and realization).
    - **5.4 Discrete and continuous Molchanov formulae**: Discrete-time split-step Feynman formula (`MolchanovDiscrete`) with non-commutativity analysis, and continuous-time Molchanov representation solving $i \partial_t \psi = -(\lambda M + V)\psi$ via $O(h^2)$ step conditioning and Grönwall uniqueness (`Molchanov`).
- **Non-theorem content**: Empirical Monte Carlo numerical experiment discussions in Section 2.4 (`sec: MonteCarloSimulations`), Remark 4.6 (`eq: MonteCalro2`, `fig: Telegrapher`), and Figure 2 (`fig:density`, `img/QW-N=100.png`, `img/density.png`) plots, together with qualitative outlook remarks in Section 6 (`Conclusion.tex`), are numerical/commentary prose rather than mathematical theorems; the analytical exponential profile $f(y, \pm 1) = e^{-|y|/2}/2$ of Remark 4.6 is verified in `telegraphExampleC0` (`ScalingLimit.lean`), and all numerical/erratum counterexamples are proved symbolically.
- **Errata**: Verified mathematical discrepancies in `arXiv:2510.12038v2` together with compiling counterexamples and proved repairs are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| `Basic.lean` | §2.1–2.3, §5.1, §5.3 | $\ell^2(\mathbb{Z} \times \mathbb{Z}^\times)$ state space, Pauli-X rotation/general/site/time coins, unitary walk operators, two-step Example 2.2 (`fig: quantum_walk_exmple`) |
| `FeynmanFormula.lean` | §2.3, §3.1 | Feynman-path series (`lemma: Poisson-like_coefficients`), 4-state Markov additive model `(S_n, Z_n, X_n)`, Feynman formula (`thm: Feynman_Formula`), canonical `Measure.infinitePi` witness |
| `PositionMarginal.lean` | §3.1 | Position marginal law `xiLaw`, interval step-integral identity `(3.3)`, probability-difference formula `(3.5)` |
| `MarkovAdditive.lean` | §3.1–3.2 | Modulo-4 Poisson probabilities `(3.7)`, doubly stochastic kernel, fourth-moment ergodic convergence `T_n / n → 0` a.s. |
| `FourierDynamics.lean` | §3.2 | Joint PMF `p_n(s, t)`, forward recurrence, tilted matrix `P_k`, Fourier inversion `(3.8)`, transpose counterexample |
| `SpectralMatrix.lean` | §3.2 | Invariant subspaces `A`, `B`, `2 × 2` blocks `A(k)`, `B(k)`, eigenvalues, eigenbases, critical Jordan-block counterexample for `prop: split_spectrum` |
| `SpectralDecomposition.lean` | §3.2, App. A | Right/left eigenvectors, `(A.11)`/`(A.19)` weights, integrability on `(-π, π)`, joint PMF spectral formula `(3.10)`, index counterexample |
| `KonnoDensity.lean` | §3.1, §3.2, §3.3.1 | Grimmett–Janson–Scudo $2 \times 2$ unitary intertwining (`remark: Relation_with_Grimmet`), `thm: absence_of_A_j`, Konno density & Bloch weight, dispersion slope normalization, `(3.2)` errata witnesses |
| `BallisticFourier.lean` | §3.3.2, App. A | Finite propagation speed, `B`-branch bridges, Parseval moments, smooth spectral diagonalization of `walkFourierMat` |
| `BallisticOscillatory.lean` | §3.3.2, App. A | Integration-by-parts stationary-phase decay and `m`-th moment convergence for basis-started rotation walks |
| `BallisticMoments.lean` | §3.3.2, App. A | Moment folding onto `konnoDensity` and Weierstrass continuous-test upgrade on `[-1, 1]` |
| `BallisticAsymptotics.lean` | §3.3.2, App. A | Unconditional proof of `lemma: integral_asymptotics` (`(3.19)–(3.21)`) on arbitrary intervals `y₁ < y₂` |
| `BallisticLimit.lean` | §3.3.2 | Reflected `-⌈a n⌉` limits `(3.25)–(3.30)`, CDF/weak convergence `thm: ballistic_limit_for_rotation`, `(3.15)`/`(3.25)`/`(3.30)`/degenerate-angle counterexamples |
| `TelegraphProcess.lean` | §4 | `IsCadlagPoissonProcess`, exponential-renewal witness, continuous telegraph `(Z_t, T_t, Y_t)`, càdlàg path bundles in `SkorokhodSpace ℝ` |
| `SkorokhodCoupling.lean` | §4 | Piecewise-linear homeomorphic time changes and Skorokhod weak convergence `lemma: classical_scaling_limit` (`(4.1)–(4.3)`) |
| `ScalingLimit.lean` | §4 | Hyperbolic scaling limit `thm: quantum_scaling_limit`, Markov shift, `O((1 + \|y\|)^{-1})` `ℓ²` criterion, `telegraphExampleC0`, `slowDecayC0` counterexample |
| `TelegraphTransport.lean` | §4 | Chirality-omission counterexample for `(4.3)`, joint continuity, uniform single-jump conditional expectation `(4.10)`, `O(h²)` expansion |
| `TelegraphPDE.lean` | §4 | Directional characteristic derivative, classical Dirac PDE system `prop: 4.3`, phase-removed Boltzmann-like & velocity-rescaled systems |
| `TelegraphCurrent.lean` | §4 | Differential probability-current identity and exponential `L²` stability for `C₀ ∩ L²` solutions |
| `TelegraphConservation.lean` | §4 | Unconditional `L²` conservation (`conservationlaw`) via Steklov approximation and normalized Gaussian witness |
| `GeneralCoin.lean` | §5.1 | General unitary coin `exp(i ϕ) Z_β exp(i θ σ₁) Z_α`, unitary gauge reduction, Feynman formula, basis-state phase relation |
| `GeneralCoinBallistic.lean` | §5.1 | Ballistic weak limit for general coins (`Corollary`), `(ϕ, β)`-invariance (`Remark`), stray-`a` density counterexample |
| `GeneralCoinScaling.lean` | §5.1 | Hyperbolic scaling limit, coupled Dirac PDE, gauge relation, and `L²` conservation for general coins |
| `InhomPoissonLimit.lean` | §5.2–5.3 | Finite-tuple combinatorics, uniform-continuity telegraph step-sum convergence, `IsInhomCadlagPoissonProcess` time-change realization |
| `SiteDependentWalks.lean` | §5.2.1 | Site-dependent global phases `exp(i V(x)) exp(i θ σ₁)`: Feynman formula and scaling limit for continuous `V : ℝ → ℝ` |
| `SiteAngleWalks.lean` | §5.2.2 | Site-dependent rotation angles `exp(i Θ(x) σ₁)`: conditional Poisson Feynman formula (`thm: site_dependent_angle_coin`) and realization |
| `TimeDependentWalks.lean` | §5.3.1–5.3.2 | Time-dependent general & site-angle walks: reversed-index Feynman formulae, canonical realizations, `n = 2` forward-index counterexamples |
| `TimeDependentScaling.lean` | §5.3.1 | Hyperbolic scaling limit to time-reversed inhomogeneous Poisson processes and ramp-rate forward-intensity counterexample |
| `MolchanovOps.lean` | §5.4 | Lattice Hilbert space `ℓ²(ℤ, ℂ)`, symmetric walk operator `M`, bounded potential `V`, `splitStepOp`, `combinedExpOp`, Schrödinger propagator |
| `MolchanovDiscrete.lean` | §5.4 | Discrete split-step Feynman formula (`MolchanovDiscrete`), constant-`V` equality, non-commutativity counterexample |
| `MolchanovStep.lean` | §5.4 | Continuous-time nearest-neighbor walk `ctWalk`, `molchanovSol`, uniform `O(h²)` one-step expansion |
| `MolchanovContinuous.lean` | §5.4 | Continuous-time Molchanov formula (`Molchanov`), discrete-space Schrödinger PDE via Grönwall uniqueness, canonical product witness |

Top-level umbrella module: [`Papers/arxiv-2510.12038.lean`](Papers/arxiv_2510_12038/).

## Formalization Notes

This document records verified mathematical discrepancies in Jean-Pierre Fouque, Tomoyuki Ichiba, and Ka Lok Lam, *"Feynman Formula for Discrete-time Quantum Walks"* (`arXiv:2510.12038v2`), together with compiling counterexamples and repaired formal statements in `Papers.arxiv_2510_12038`.

1. **Absolute values and non-degeneracy in Konno's ballistic density (`Section3.tex`, line 20, `(3.2)`; lines 297–303, Theorem 3.7)**
   - **Discrepancy**: Equation `(3.2)` defines $f_K(y; \theta) := \frac{1}{\pi} \frac{\sin \theta}{(1 - y^2)\sqrt{\cos^2 \theta - y^2}} \mathbf{1}_{|y| \le \cos \theta}$, omitting absolute values on $\sin \theta$ and $\cos \theta$. Under the standing assumption $\theta \in (0, 2\pi)$ (`Section2.tex`, line 262), $f_K$ becomes strictly negative when $\sin \theta < 0$ (e.g., $\theta = 7\pi/4$) and vanishes identically when $\cos \theta < 0$ (e.g., $\theta = 3\pi/4$). Furthermore, Theorem 3.7 (and Corollary 5.2) implicitly exclude $\cos \theta = 0$ and $\sin \theta = 0$: at $\theta = \pi/2$, $f_K(\cdot; \pi/2) \equiv 0$, while at $\theta = \pi$, the walk translates deterministically and $\Xi_n / n$ concentrates at $1$ rather than the identically zero limiting measure.
   - **Counterexamples**:
     - `konnoDensityLiteral_seven_pi_div_four_neg` (`KonnoDensity.lean`): `konnoDensityLiteral (7 * Real.pi / 4) 0 < 0`.
     - `konnoDensityLiteral_three_pi_div_four_eq_zero` (`KonnoDensity.lean`): `konnoDensityLiteral (3 * Real.pi / 4) y = 0` for all `y : ℝ`.
     - `integral_konnoDensity_pi_div_two_ne_one` (`KonnoDensity.lean`): `(∫ y : ℝ, konnoDensity (Real.pi / 2) y) ≠ 1`.
     - `not_tendstoInDistribution_konnoMeasure_pi` (`BallisticLimit.lean`): at `θ = π`, `(xiLaw Real.pi (blochInitState 1 0) _ n).real {n/2 < x ≤ 3n/2}` tends to `1 ≠ 0`.
   - **Repair**: Formalized with $|\sin \theta|$ and $|\cos \theta|$ in `konnoDensity` (`KonnoDensity.lean`), agreeing with `konnoDensityLiteral` when $\sin \theta \ge 0$ and $\cos \theta \ge 0$ (`konnoDensity_eq_literal`), and assuming `Real.cos θ ≠ 0` and `Real.sin θ ≠ 0` in `tendstoInDistribution_ballistic_rotation` (`BallisticLimit.lean`) and `tendstoInDistribution_ballistic_generalCoin` (`GeneralCoinBallistic.lean`).

2. **Matrix transpose in the Fourier recurrence (`Section3.tex`, lines 120 and 136, `(3.8)`)**
   - **Discrepancy**: Equations `(3.6)–(3.7)` define $(P_k)_{s', s} = e^{i k f(s')} p(s', s)$ and $\hat p_{n+1}(s, k) = \sum_{s'} \hat p_n(s', k) (P_k)_{s', s}$, i.e., row-vector left multiplication by $P_k$. Lines 120 and 136 write column-vector right multiplication $\hat p_{n+1}(k) = P_k \hat p_n(k)$ and $(P_k^n \hat p_0(k))(s)$ with $\hat p_0(k) = [1, 0, 0, 0]^T$, which omits the transpose $P_k^T$ because $p_1 \neq p_3$ for $0 < \theta < \pi$.
   - **Counterexample**: `tiltedMatrix_mulVec_single_zero_ne_jointFourier` (`FourierDynamics.lean`) proves `(tiltedMatrix θ 0 *ᵥ Pi.single 0 1) 1 ≠ jointFourier P N 1 1 0` for all $0 < \theta < \pi$.
   - **Repair**: `jointFourier_eq_tiltedMatrix_pow` and `jointFourier_eq_transpose_pow_mulVec` (`FourierDynamics.lean`) prove $\hat p_n(s, k) = (P_k^n)_{0, s} = ((P_k^T)^n \hat p_0(k))(s)$.

3. **Non-diagonalizability of $A(k)$ at critical wavenumbers (`Section3.tex`, lines 140–150, `Proposition 3.2`)**
   - **Discrepancy**: Proposition 3.2 asserts that both $A(k)$ and $B(k)$ are diagonalizable for every $k \in (-\pi, \pi)$. However, for any $\theta > 0$, at the critical wavenumber $k = \arccos((\cosh \theta)^{-1}) \in (0, \pi/2)$ where $\cos^2 k \cosh^2 \theta = 1$, $A(k)$ has repeated eigenvalue $e^{-\theta}$ and nonzero off-diagonal entry $A(k)_{0,1} = e^{-\theta} e^{ik} \sinh \theta \neq 0$, forming a non-diagonalizable Jordan block.
   - **Counterexample**: `not_exists_isDiag_conj_matrixA_crit` (`SpectralMatrix.lean`) proves that for every $\theta > 0$, there exists $k \in (-\pi, \pi)$ for which no invertible $2 \times 2$ complex matrix $P$ diagonalizes $A(k)$.
   - **Repair**: `exists_isDiag_conj_matrixB` proves $B(k)$ is unconditionally diagonalizable, while `exists_isDiag_conj_matrixA` (`SpectralMatrix.lean`) proves $A(k)$ is diagonalizable whenever $\cos^2 k \cosh^2 \theta \neq 1$; `SpectralDecomposition.lean` handles the inverse-square-root integrable singularity at the critical locus without requiring diagonalizability of $A(k)$ there.

4. **1-based vs 0-based initial-state index in `(3.11)–(3.12)` (`Section3.tex`, lines 177–185)**
   - **Discrepancy**: Equations `(3.10)–(3.12)` print $r_{A,j}(k, 1)$ and $r_{B,j}(k, 1)$ in the definitions of $A_{n,j}(s,t)$ and $B_{n,j}(s,t)$ (using 1-based first coordinate indexing that collides with state $1 \in \Omega = \{0, 1, 2, 3\}$), whereas `Appendix1.tex` line 17 correctly uses $0$-based $r_{B,j}(k, 0)$ corresponding to initial state $S_0 = 0$.
   - **Counterexample**: `sum_spectralIntegrals_at_one_zero_ne_jointPMF` (`SpectralDecomposition.lean`) proves that evaluating the sum with index `1 : ZMod 4` at $n = 0, s = 0, t = 0$ yields $0 \neq 1 = p_0(0, 0)$.
   - **Repair**: `spectralIntegralA`, `spectralIntegralB`, and `jointPMF_eq_sum_spectralIntegrals` (`SpectralDecomposition.lean`) use state index `0 : ZMod 4` matching `Appendix1.tex` line 17.

5. **Floor vs ceiling in the cross term of `(3.15)` (`Section3.tex`, line 266)**
   - **Discrepancy**: Equation `(3.15)` prints $\psi_n^+(\lfloor a n \rfloor, z) \overline{\psi_n^-(\lfloor a n \rfloor, z)}$ in the cross term of the step-integral expansion for $\mathbb{P}(y_1 < \Xi_n / n \le y_2)$, whereas the step-integral identity `(3.3)` and the diagonal terms on line 265 require $\lceil a n \rceil$.
   - **Counterexample**: `xiLaw_blochInitState_floor_cross_ne` (`BallisticLimit.lean`) shows inequality at $n = 1$, $\theta = \pi/4$, $R = 1/\sqrt{2}$, $L = i/\sqrt{2}$, $(y_1, y_2) = (0, 1)$, where the true interval probability is $0$ while the floor-cross integral evaluates to $1/2$.
   - **Repair**: `xiLaw_blochInitState_real_Ioc_eq_intervalIntegral` (`BallisticLimit.lean`) proves `(3.15)` using `⌈a * (n : ℝ)⌉` in all three terms.

6. **Index sign $\lceil -a n \rceil$ vs $-\lceil a n \rceil$ in `(3.25)–(3.26)` (`Section3.tex`, lines 307 and 310)**
   - **Discrepancy**: Equations `(3.25)–(3.26)` write $\lceil -a n \rceil$ in place of $-\lceil a n \rceil$ (whereas lines 314 and 328 write $-\lceil a n \rceil$). For non-integer $a n$, $\lceil -a n \rceil \neq -\lceil a n \rceil$.
   - **Counterexample**: `ceil_neg_one_half_ne_neg_ceil` (`BallisticLimit.lean`) witnesses $\lceil (-1/2) \cdot 1 \rceil \neq -\lceil (1/2) \cdot 1 \rceil$.
   - **Repair**: `sum_norm_sq_rotQuantumWalk_basisVec_pos`, `sum_norm_sq_rotQuantumWalk_basisVec_neg`, and `sum_rotQuantumWalk_basisVec_cross` (`BallisticLimit.lean`) evaluate at `-⌈a * (n : ℝ)⌉`, yielding the exact continuum limits `(3.28)–(3.30)`.

7. **Omitted $\tan \theta$ in `(3.30)` (`Section3.tex`, line 326)**
   - **Discrepancy**: Equation `(3.30)` evaluates $\lim_n n \int_{\lfloor n y_1 \rfloor/n}^{\lfloor n y_2 \rfloor/n} \sum_{z=\pm 1} \psi_n^+(\lceil a n \rceil, z) \overline{\psi_n^-(\lceil a n \rceil, z)} \, da$ on line 325 with integrand $-i a(1+a)\tan\theta + i(-a)(1-a)\tan\theta$, which equals $-2 i a \tan\theta$, and multiplies by $\frac{4}{8} = \frac{1}{2}$ to print $-i \int_{y_1}^{y_2} a f_K(a; \theta) \, da$ on line 326, omitting $\tan \theta$ (which reappears on line 333).
   - **Counterexample**: `integral_sum_basisVec_cross_omit_tan_ne` (`BallisticLimit.lean`) proves the missing-`tan θ` integral differs at $\theta = \pi/3$, $y_1 = 0$, $y_2 = 1/4$.
   - **Repair**: `tendsto_integral_sum_basisVec_cross` (`BallisticLimit.lean`) proves the limit $-i \int_{y_1}^{y_2} a \tan \theta \, f_K(a; \theta) \, da$.

8. **Running sum index and omitted chirality sign in Lemma 4.1 (`Section4.tex`, lines 15–19, `(4.3)`)**
   - **Discrepancy**: Lines 15–19 define $X_n^\epsilon = \lfloor y/\epsilon \rfloor - \sum_{j=0}^{n-1} (-1)^{S_n^\epsilon}$ (writing $S_n^\epsilon$ for the running index $S_j^\epsilon$) and write $Y_t = y - T_t$ in `(4.3)` and line 19, omitting the initial chirality factor $z \in \{\pm 1\}$ from $Z_j = (-1)^{S_j} z$ (whereas lines 52–58 in Theorem 4.2 use $Y_t = y - z T_t$ and $\lfloor y/\epsilon \rfloor - z T_{\lfloor t/\epsilon \rfloor}^\epsilon$ for both $z = \pm 1$). At $z = -1$, $y - T_t$ and $y - z T_t$ have distinct distributions for $t > 0$.
   - **Counterexamples**: `not_identDistrib_telegraphPos_neg_one_omitted_chirality` and `telegraphPos_neg_one_ne_omitted_chirality` (`TelegraphTransport.lean`) show that at $z = -1, t = 1$, $y - (-1) T_1$ and $y - T_1$ fail to be identically distributed.
   - **Repair**: `rescaledPosPath` and `telegraphPosPath` (`TelegraphProcess.lean`, `SkorokhodCoupling.lean`) include `z : ℤˣ` and prove weak convergence `tendstoInDistribution_rescaledPosPath` in `SkorokhodSpace ℝ` for both $z = \pm 1$.

9. **`\ell^2` lattice-sampling hypothesis beyond $C_0(\mathbb{R})$ (`Section4.tex`, lines 38–42, Theorem 4.2; `Section5.tex`, lines 92, 154–155, 237–238)**
   - **Discrepancy**: Theorem 4.2 (and its extensions in Section 5.1, 5.2.1, and 5.3.1) states that for any $f(\cdot, \pm 1) \in C_0(\mathbb{R})$, $\psi_0^\epsilon(x, z) := f(\epsilon x, z)$ defines a state vector $\psi_0^\epsilon \in \ell^2(\mathbb{Z} \times \{\pm 1\})$. Continuity and vanishing at infinity alone do not guarantee square-summability of lattice samples.
   - **Counterexample**: `not_memℓp_rescaledInitFun_slowDecayC0` (`ScalingLimit.lean`) constructs $f(y, z) = (1 + |y|)^{-1/2} \in C_0(\mathbb{R}, \mathbb{C})$ (`slowDecayC0`) whose unit sampling $\psi_0^1 \notin \ell^2(\mathbb{Z} \times \{\pm 1\})$.
   - **Repair**: `tendsto_quantum_scaling_limit`, `tendsto_generalCoin_scaling_limit`, `tendsto_sitePhase_scaling_limit`, and `tendsto_timeInhom_scaling_limit` include the explicit square-summability assumption `∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2` stated on `Section4.tex` line 40, while `memℓp_rescaledInitFun_of_le_one_add_abs` (`ScalingLimit.lean`) supplies a verified $O((1 + |y|)^{-1})$ sufficient condition.

10. **Stray factor $a$ in Section 5.1 Corollary (`Section5.tex`, line 67)**
    - **Discrepancy**: The Corollary on `Section5.tex` line 67 prints the limiting density as $f_K(a; \theta) \{1 + a[|R|^2 - |L|^2 + 2 \tan \theta \, \Im(\alpha^2 R \overline{L}) a]\}$, placing a stray factor $a$ inside the square brackets so the interference term carries $a^2$ instead of $a$ (line 78 omits the stray $a$ inside the bracket while typesetting `da` inside `\{...\}`). Whenever $\cos \theta \neq 0$, $\sin \theta \neq 0$, and $\Im(\alpha^2 R \overline{L}) \neq 0$, the literal expression from line 67 does not integrate to $1$.
    - **Counterexample**: `integral_generalCoin_cor52_literal_ne_one` (`GeneralCoinBallistic.lean`) proves that at $\theta = \pi/4, \alpha = 1, R = 1/\sqrt{2}, L = -i/\sqrt{2}$, the integral over $\mathbb{R}$ of the line-67 expression equals $1 + \int_{\mathbb{R}} a^2 f_K(a; \pi/4) \, da \neq 1$.
    - **Repair**: `tendsto_generalXiLaw_Ioc` and `tendstoInDistribution_ballistic_generalCoin` (`GeneralCoinBallistic.lean`) prove convergence to `konnoMeasure θ (α ^ 2 * R) L` with density $f_K(a; \theta)(1 + a(|R|^2 - |L|^2 + 2\tan\theta\,\Im(\alpha^2 R \overline{L})))$.

11. **Time-index reversal in discrete time-dependent Feynman formulae (`Section5.tex`, lines 226–228 and 257–261)**
    - **Discrepancy**: Because the walk evolution $\psi_n = W_n W_{n-1} \cdots W_1 \psi_0$ applies $W_1$ first and $W_n$ last, the $j$-th step of the Feynman expansion accesses coin $C_{n + 1 - j}$ (in 1-based indexing; `n - 1 - j` in 0-based indexing). Lines 226–228 and 257–261 write forward-indexed coin parameters $\alpha_j, \beta_j, \theta_j$ and $\Theta_j(X_j)$, which disagree with $\psi_n$ as soon as the coins vary with step index.
    - **Counterexamples**:
      - `feynman_formula_timeInhom_generalCoin_forward_ne` (`TimeDependentWalks.lean`): explicit $n = 2$ counterexample with $\theta_0 = \pi/4$, $\theta_1 = \pi/2$ showing inequality against the forward-indexed formula.
      - `feynman_formula_timeInhom_siteAngleCoin_forward_ne` (`TimeDependentWalks.lean`): explicit $n = 2$ counterexample for time- and site-dependent rotation angles.
    - **Repair**: `feynman_formula_timeInhom_generalCoin` and `feynman_formula_timeInhom_siteAngleCoin` (`TimeDependentWalks.lean`) pair driving count `N j` with reversed step index `n - 1 - j` and non-negative angle parameters `Θ_j : ℤ → ℝ≥0` (`Θ_j ≥ 0` for the conditional Poisson law `Poi(Θ_{n-1-j}(X_j))`), matching `Section5.tex` lines 226–228 and 257–261 after reversing `(θ_j)` / `(Θ_j)`.

12. **Time-reversed intensity in Section 5.3.1 scaling limit (`Section5.tex`, lines 239–241)**
    - **Discrepancy**: Reflecting the step-index reversal in item 11, the continuous-time scaling limit of $\psi_{\lfloor t/\epsilon \rfloor}^{(\epsilon \lambda(\epsilon j))}(\lfloor y/\epsilon \rfloor, z)$ (line 239 also prints `[y/z]` as a slip for `[y/\epsilon]`) is driven on $[0, t]$ by an inhomogeneous Poisson process $(N_s)_{s \in [0, t]}$ with time-reversed intensity $s \mapsto \lambda(t - s)$, rather than the forward intensity $\lambda(s)$ stated on line 241.
    - **Counterexample**: `timeInhomScaling_forward_ne` (`TimeDependentScaling.lean`) exhibits a strictly positive continuous piecewise-linear rate `timeInhomRampRate` and compactly supported `tentChiralityProfile` at `(t, y, z) = (2, 0, 1)` for which the reversed-intensity expectation strictly separates from the forward-intensity expectation.
    - **Repair**: `tendsto_timeInhom_scaling_limit` and `tendsto_timeInhomRot_scaling_limit` (`TimeDependentScaling.lean`) establish pointwise convergence to `timeInhomScalingSol` driven by `IsInhomCadlagPoissonProcess P N (fun s ↦ lam (t - s))`.

13. **Non-commutativity of $M$ and $V$ in discrete-time `MolchanovDiscrete` (`Section5.tex`, lines 271 and 287–288)**
    - **Discrepancy**: Line 271 defines the amplitude step $\psi_{n+1}(x) = e^{i(\lambda M + V(x))} \psi_n(x)$, and lines 287–288 equate $e^{i \lambda M} e^{i V}$ (obtained from the discrete Feynman expectation `e^{\lambda n} \E_{0, x}[i^{S_n} e^{i \sum_{j=1}^n V(X_j)} \psi_0(X_n)]`) with $e^{i(\lambda M + V)}$. Because the nearest-neighbor operator $M$ and multiplication operator $V$ do not commute when $V$ is non-constant, $e^{i \lambda M} e^{i V} \neq e^{i(\lambda M + V)}$ in general. (The continuous-time Molchanov formula in Proposition 5.14 holds unconditionally without commutativity.)
    - **Counterexamples**: `splitStep_ne_combined_exp` and `discreteMolchanovSol_ne_combined_exp_counterexample` (`MolchanovDiscrete.lean`) verify that for $V(x) = \frac{1}{10} \mathbf{1}_{x=1}$, $\lambda = \frac{1}{10}$, $n = 1$, $\psi_0 = \delta_0$, at $x = 1$, the real part of the split-step / Feynman expectation is strictly positive while that of `combinedExpOp` is strictly negative.
    - **Repair**: `discreteMolchanovSol_eq_splitStep_pow` (`MolchanovDiscrete.lean`) proves exact equality with `(splitStepOp V hV lam) ^ n = (exp(i λ M) * exp(i V)) ^ n`, and `discreteMolchanovSol_eq_combined_exp_of_const` proves agreement with `(combinedExpOp V hV lam) ^ n` when $V$ is constant.

14. **Initial-state space notation in `(2.2)` (`Section2.tex`, line 41)**
    - **Discrepancy**: `Section2.tex` line 41 writes $\psi_0 \in L(\ell_2(\mathbb{Z}) \otimes \ell_2(\{\pm 1\}))$, a typographical slip for $\psi_0 \in \ell_2(\mathbb{Z}) \otimes \ell_2(\{\pm 1\})$ (as used throughout Sections 3–5).
    - **Repair**: Initial states are formalized in `StateSpace := lp (fun _ : ℤ × ℤˣ ↦ ℂ) 2` (`Basic.lean`).
