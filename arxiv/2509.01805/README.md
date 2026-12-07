# Formalization of *Wave-number lock-in in buckled elastic structures: an analogue to parametric instabilities* (`arXiv:2509.01805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 mathematical formalization of the analytical theory, Floquet–Hill spectral formulation,
unmodulated buckling thresholds, Bloch wave unit-cell reductions, and statement repairs from
[`arXiv:2509.01805v1`](https://arxiv.org/abs/2509.01805v1), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` placeholders.

## Source & Attribution

- **Title**: *Wave-number lock-in in buckled elastic structures: an analogue to parametric instabilities*
- **Author(s)**: Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus
- **Copyright**: Copyright © 2025 Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01805v1 (`arXiv:2509.01805v1`); DOI: https://doi.org/10.1103/56q8-bjw2; Published (math-ph, DOI 10.1103/56q8-bjw2)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verified unconditionally under standard Lean axioms**:
  - Physical parameterizations, dimensional nonlinear and linearized equations of motion, and exact time/space nondimensionalizations for both the vertically driven inverted pendulum (`InvertedPendulum`) and the axially compressed Euler–Bernoulli beam on a spatially modulated Winkler foundation (`WinklerBeam`).
  - Complete proof of the unmodulated (`K₁ = 0`) Winkler buckling threshold $P_{\mathrm{cr}} = 2\sqrt{K_0 EI}$ ($\bar{P}_{\mathrm{cr}} = 8\pi^2$) and minimal buckling wavelength $\lambda_0 = 2\pi(EI/K_0)^{1/4}$, including nonexistence of nontrivial globally bounded $C^4$ solutions, periodic/sinusoidal modes, and purely imaginary characteristic roots below threshold (`unmod_no_bounded_nontrivial_below_pCritUnmod`, `unmod_eq_zero_of_isBounded_isWinklerSol`, `PaperLib.Analysis.ODE.Biquadratic`).
  - First-order companion systems $J(\xi)$, continuous periodic propagator theory, Liouville–Floquet monodromy determinants ($\exp(-\bar{C} T)$ for the pendulum; $1$ for the Winkler beam), exact three-mode Fourier expansions $J_0 + J_1 e^{i\bar{\Omega}\xi} + J_{-1} e^{-i\bar{\Omega}\xi}$, infinite Hill harmonic-balance equivalence for $C^1$ Floquet series, and finite Hill truncation matrices (`(2M+1)N`, in particular `38 × 38` at `M = 9`) with exact overflow residuals (`PaperLib.Analysis.ODE.HillHarmonicBalance.{Companion,FloquetModes,HarmonicBalance}`).
  - Time-Brillouin zone folding, non-existence of single-harmonic Hill modes under nonzero modulation, exact rational subharmonic periodicity ($qT$-periodicity), and non-periodicity (`¬ Function.IsPosPeriodic`) of irrational Floquet/Bloch modes via Bohr–Fourier spectra (`PaperLib.Analysis.Fourier.Quasiperiodic`).
  - Initial-value unboundedness vs. boundary-value bounded mode selection, Liouville damping-removal transformation, underdamped non-lock-in damping rate ($\Re(s) = -\bar{C}/2$) and exponential decay vs. instability frequency lock-in ($\Im(s)/\bar{\Omega} \in \{0, 1/2\}$), and rigorous Gronwall–Duhamel–Wronskian monodromy bounds for a concrete damped subharmonic lock-in pendulum (`C̄ = 1/80`, `Ā = 1/20`, `Ω̄ = 2`).
  - Modulated elastic strip geometry, Bloch boundary conjugation symmetry reducing $[0, 1/L^*)$ to $[0, 0.5/L^*]$, extended reciprocal spectra $\tilde{\nu}^* = n/\lambda_{\mathrm{mod}} \pm \tilde{\nu}$, repaired continuous unit-cell Bloch-mode reconstruction `blochExtend`, and real $2^{14}$-point DFT conjugate symmetry (`PaperLib.Analysis.Fourier.CyclicDecimation`).
- **Outside formal scope**: ABAQUS finite-element mesh sweeps, empirical spline interpolations on discrete numerical datasets, and physical elastomer fabrication and compression tests in the later experimental/FE appendices of `mainPRL.tex` are empirical computations/measurements rather than mathematical theorems; only their underlying mathematical models, symmetries, geometric parameters, and analytical predictions are formalized.
- **Documented statement discrepancies**: Several formulas and sweeping periodicity/threshold claims in `mainPRL.tex` fail as written under the paper's own standing assumptions. Each is disproved on physical parameters and paired with its repaired theorem in [Formalization Notes](#formalization-notes).

## Source-to-Formalization Mapping

All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2509_01805` under [`Papers/arxiv_2509_01805/`](Papers/arxiv_2509_01805/):

| Source section (`mainPRL.tex`) | Formalization module | Key mathematical content |
| :--- | :--- | :--- |
| Main text *"A boundary value analogue"* (ll. 104–147); Appendix B (*Modulated Winkler Foundation*, ll. 350–453); Appendix C.2 (ll. 683–760) | [`Winkler.lean`](Papers/arxiv_2509_01805/Winkler.lean) | `WinklerBeam`, `IsWinklerSol`, `IsNondimWinklerSol`, unmodulated threshold `P_cr = 2√(K₀ EI)` & minimality, `4 × 4` companion `winklerJ`, unit monodromy det, repaired `J₁ = J₋₁` (`-8π⁴ K̄`), `(0.4, 0.42)`, `(0.4, 0.57)`, `(0, 1/3)` benchmarks |
| Main text *"A physical realization"* (ll. 155–227); Appendix D (Sections D.1–D.2, ll. 763–919, 976) | [`BlochStrip.lean`](Papers/arxiv_2509_01805/BlochStrip.lean) | `ModulatedStrip`, `lamRec = 3.256 H₀`, `IsBlochPerturbation`, conjugation folding to `[0, 0.5/L*]`, `extendedWavenumber`, `paperBlochReconstruction`, repaired `blochExtend` & `continuous_blochExtend`, `ZMod (2 ^ 14)` DFT symmetry, experimental/FE strips |
| Appendix A (*Parametric Pendulum*, ll. 261–348); Appendix C.1 (ll. 621–654) | [`Pendulum.lean`](Papers/arxiv_2509_01805/Pendulum.lean) | `InvertedPendulum`, `IsNonlinearPendulumSol`, equilibrium `θ = 0`, rescaled & linearized ODEs, `IsNondimPendulumSol`, `2 × 2` companion `pendulumJ`, Liouville det `exp (-C̄ T)`, three-mode Fourier expansion, `paperDampedPendulum`, `lockInCounterexamplePendulum` |
| Main text (ll. 133–146); Appendix C (*Floquet Theory*, ll. 456–760) | [`FloquetHill.lean`](Papers/arxiv_2509_01805/FloquetHill.lean) | `hasDerivAt_floquetSeries_pendulum_iff_hillApply`, `pendulumHillMatrix` (`38 × 38` at `M = 9`), `winklerHillMatrix`, truncated ODE residuals, Brillouin folding, non-single-harmonic coupling, irrational non-periodicity, IVP vs. BVP stability, Hill & `1/3`-subharmonic errata |
| Appendix C.1 (Eq. (53), ll. 660–672); Appendix C.2 (l. 748) | [`DampedLockIn.lean`](Papers/arxiv_2509_01805/DampedLockIn.lean) | `liouvilleJ`, `isNondimPendulumSol_iff_liouville`, multiplier scaling, conjugate symmetry, underdamped non-lock-in decay `floquetMode_pendulum_decay_of_nonLockIn`, instability lock-in `floquetMode_pendulum_lockIn_of_re_pos`, Eq. (53) errata, Gronwall/Duhamel/Wronskian `source_erratum_damped_lockIn_threshold` |

### Reusable Mathematical Infrastructure

- [`PaperLib/Analysis/ODE/Biquadratic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/Biquadratic.lean): one-dimensional Helmholtz operators, harmonic-oscillator classification, fourth-order biquadratic characteristic polynomials and discriminants (`ODE.biquadraticPoly`, `ODE.biquadraticDisc`), and four-mode classification of `ODE.IsBiquadraticODESol` for `b < 0` (used with `Papers/arxiv_2509_01805/Winkler.lean` for bounded-solution nonexistence below critical load).
- [`PaperLib/Analysis/ODE/ComplexFloquet.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/ComplexFloquet.lean): complex matrix Floquet representations, multiplier characterization, and time-Brillouin folding numbers.
- [`PaperLib/Analysis/ODE/HillHarmonicBalance/Companion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/HillHarmonicBalance/Companion.lean), [`FloquetModes.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/HillHarmonicBalance/FloquetModes.lean), and [`HarmonicBalance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/HillHarmonicBalance/HarmonicBalance.lean): $n$-th order scalar companion systems, `floquetMode` conjugation/stability/subharmonics, Bohr–Fourier quasiperiodic non-periodicity, exact `hillApply` equivalence, and finite `hillTruncMatrix` overflow residuals.
- [`PaperLib/Analysis/Fourier/Quasiperiodic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/Quasiperiodic.lean): Bohr–Fourier coefficients and non-periodicity from two incommensurate nonzero frequencies.
- [`PaperLib/Analysis/Fourier/CyclicDecimation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/CyclicDecimation.lean): DFT properties on `ZMod N`, including real-signal conjugate symmetry (`ZMod.dft_real_neg`).

## Building and Checking

Run scoped verification commands from the repository root:

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2509_01805.Pendulum \
  Papers.arxiv_2509_01805.Winkler \
  Papers.arxiv_2509_01805.BlochStrip \
  Papers.arxiv_2509_01805.FloquetHill \
  Papers.arxiv_2509_01805.DampedLockIn
lake exe axioms \
  --module Papers.arxiv_2509_01805.Pendulum \
  --module Papers.arxiv_2509_01805.Winkler \
  --module Papers.arxiv_2509_01805.BlochStrip \
  --module Papers.arxiv_2509_01805.FloquetHill \
  --module Papers.arxiv_2509_01805.DampedLockIn
```

## Formalization Notes

All line and section references below refer to the compiled text in
`mainPRL.tex` (`arXiv:2509.01805v1`, DOI `10.1103/56q8-bjw2`).

### 1. Damped Pendulum Frequency Lock-In Threshold (Appendix C.1, l. 671)

- **Compiled source statement** (`mainPRL.tex`, Appendix C, Subsection C.1 *"Floquet theory for the Inverted Pendulum"*, l. 671):
  *"Due to the structure of our problem, when we have frequency lock-in, $\max(\Re(s)-\bar{C})$ is positive and the solution grows unbounded with time."*
- **Discrepancy**:
  Under the Liouville transformation $\theta(\tau) = e^{-\bar{C}\tau/2} u(\tau)$, the damped Mathieu equation $\theta'' + \bar{C}\theta' + (1 + \bar{A}\cos\bar{\Omega}\tau)\theta = 0$ is equivalent to the trace-free undamped Hill equation $u'' + (1 - \bar{C}^2/4 + \bar{A}\cos\bar{\Omega}\tau)u = 0$ (`isNondimPendulumSol_iff_liouville`). Consequently, every Floquet exponent $s$ of the damped system relates to an undamped Floquet exponent $s_u$ by $s = s_u - \bar{C}/2$ (`exists_eigenvector_pendulumJ_iff_liouvilleJ`). Instability and unbounded growth occur whenever $\Re(s) > 0$, i.e., $\Re(s_u) > \bar{C}/2$, whereas $\Re(s) - \bar{C} > 0$ is the strictly stronger condition $\Re(s_u) > 3\bar{C}/2$. Whenever a damped pendulum lies in the lock-in regime $\bar{C}/2 < \Re(s_u) < 3\bar{C}/2$, it exhibits frequency lock-in ($\Im(s)/\bar{\Omega} = 1/2$) and unbounded growth ($\max \Re(s) > 0$), yet $\Re(s') - \bar{C} < 0$ for every Floquet exponent $s'$.
- **Physical counterexample** (`Papers/arxiv_2509_01805/DampedLockIn.lean`):
  `lockInCounterexamplePendulum` ($M = 1$, $L = 1$, $k = 2$, $c = 1/80$, $g = 1$, $A = 1/80$, $\Omega = 2$, satisfying `InvertedPendulum.IsPhysical` with $\bar{C} = 1/80$, $\bar{A} = 1/20$, $\bar{\Omega} = 2$, $\bar{T} = \pi$). Theorem `source_erratum_damped_lockIn_threshold` constructs a continuous $\pi$-periodic nonzero Floquet mode $(s, r)$ with $\Im(s)/\bar{\Omega} = 1/2$, $\Re(s) > 0$, and an unbounded solution of `IsNondimPendulumSol`, while proving that every nonzero Floquet pair $(s', r')$ satisfies $\Re(s') - \bar{C} < 0$.
- **Repaired threshold**: Instability and unboundedness at lock-in require $\max \Re(s) > 0$ (equivalently $\max \Re(s_u) > \bar{C}/2$), not $\max(\Re(s) - \bar{C}) > 0$.

### 2. Damped Pendulum Conjugate Fourier Ansatz (Appendix C.1, Eq. (53), ll. 664–667)

- **Compiled source statement** (`mainPRL.tex`, Appendix C.1, Eq. (53), l. 665):
  $$\hat{\theta}(\tau) = \sum_{h \in \mathbb{Z}} r^h \cdot e^{(ih\bar{\Omega} + s - \bar{C}/2)\tau} + \sum_{h \in \mathbb{Z}} r^{*h} \cdot e^{(ih\bar{\Omega} - s - \bar{C}/2)\tau}.$$
- **Discrepancy**:
  1. If $s$ denotes a Floquet exponent of the damped companion system $J(\tau)$, its real part already incorporates the viscous shift $-\bar{C}/2$, so subtracting $\bar{C}/2$ again in $s - \bar{C}/2$ double-counts the damping and fails the damped equation of motion (`source_erratum_damped_ansatz_double_damping` on `paperDampedPendulum 0` with $\bar{A} = 0$, $\bar{C} = 0.001$). Moreover, the complex conjugate of $s$ is $\bar{s}$ (`star s`), whereas $-s - \bar{C}/2 \neq \bar{s}$ whenever $\Re(s) \neq -\bar{C}/4$ (`source_erratum_damped_ansatz_conj_ne`; in particular for underdamped modes where $\Re(s) = -\bar{C}/2$).
  2. Even if $s$ instead denotes the undamped Liouville exponent $s_u$ so that the first exponent is $s_u - \bar{C}/2$, its complex conjugate is $\bar{s}_u - \bar{C}/2$, which disagrees with $-s_u - \bar{C}/2$ whenever $\Re(s_u) \neq 0$, i.e., throughout every instability tongue (`source_erratum_damped_ansatz_undamped_conj_ne`).
- **Repaired formulation**:
  If $s$ is the Floquet exponent of the damped system `pendulumJ p`, the conjugate pair has exponents $s$ and $\bar{s}$ (`floquetMode_pendulum_conj_sol`); if $s_u$ is the undamped Liouville exponent, the damped exponents are $s_u - \bar{C}/2$ and $\bar{s}_u - \bar{C}/2$ (`hasDerivAt_pendulumJ_of_liouvilleJ`).

### 3. Modulated Winkler Fourier Mode Matrices $J_1, J_{-1}$ (Appendix C.2, ll. 716, 720)

- **Compiled source statement** (`mainPRL.tex`, Appendix C.2, ll. 713–722):
  The `(4, 1)` entry (0-indexed `(3, 0)`) of $J_1$ and $J_{-1}$ is printed as $-8\pi^2\bar{K}$.
- **Discrepancy**:
  The `(4, 1)` entry of $\mathbf{J}(\bar{x})$ on l. 695 is $-16\pi^4 - 16\pi^4 \bar{K}\cos(\bar{\Omega}\bar{x})$. Since $\cos(\bar{\Omega}\bar{x}) = \tfrac{1}{2}(e^{i\bar{\Omega}\bar{x}} + e^{-i\bar{\Omega}\bar{x}})$, the exact first-harmonic matrix entry in $J_1$ and $J_{-1}$ is $-8\pi^4 \bar{K}$, not $-8\pi^2 \bar{K}$.
- **Witness & repair** (`Papers/arxiv_2509_01805/Winkler.lean`):
  `source_erratum_winkler_J1_ne` proves the discrepancy at $\bar{x} = 0$ for every `b : WinklerBeam` with $\bar{K} \neq 0$ (including `paperWinklerBeam_lockIn_regime` at $\bar{K} = 0.4$), while `winklerJ1`, `winklerJNeg1`, and `winklerJ_eq_hillFourierEval` establish the exact decomposition with $-8\pi^4\bar{K}$.

### 4. Rational Subharmonic Modes Classified as Quasi-Periodic (ll. 141, 672, 816–817)

- **Compiled source statements** (`mainPRL.tex`, l. 141, l. 672, and ll. 816–817):
  State that whenever $\Im(s)/\bar{\Omega}$ (respectively $\tilde{\nu}\lambda_{\mathrm{mod}}$) does not lie in $\mathbb{Z} \cup (\mathbb{Z} + \tfrac{1}{2})$, the resulting mode contains incommensurate frequencies with no single common period and is therefore quasi-periodic.
- **Discrepancy**:
  Every rational value $p/q \in \mathbb{Q}$ ($q \in \mathbb{N}_{>0}$) produces a strictly periodic subharmonic mode of period $q\bar{T}$ (respectively $q\lambda_{\mathrm{mod}}$); only irrational values $\Im(s)/\bar{\Omega} \notin \mathbb{Q}$ (with at least two nonzero Fourier harmonics) produce genuine non-periodic modes (`¬ Function.IsPosPeriodic`). In particular, finite-resolution DFT peaks such as $\tilde{\nu}\lambda_{\mathrm{mod}} = 0.71$ (l. 217) correspond mathematically to rational subharmonics of period $100\,\lambda_{\mathrm{mod}}$ unless the true infinite-strip wavenumber ratio is irrational.
- **Physical counterexamples & repairs**:
  - `source_erratum_pendulum_rational_subharmonic` (`Papers/arxiv_2509_01805/FloquetHill.lean`): physical unforced undamped pendulum `{ M := 1, L := 1, k := 2, c := 0, g := 1, A := 0, Ω := 3 }` has Floquet mode $(s, r)$ with $s = i$ in the first Brillouin zone ($\Im(s)/\bar{\Omega} = 1/3 \in (0, 1/2)$), $\bar{T}$-periodic factor $r(\tau) = [1, i]^\top$, and real first coordinate $\cos(\tau)$ solving `IsNondimPendulumSol` with exact period $3\bar{T} = 2\pi$ (neither $\bar{T}$- nor $2\bar{T}$-periodic).
  - `paperWinklerBeam_unmod_subharmonic_regime` (`Papers/arxiv_2509_01805/Winkler.lean`): unmodulated physical beam `paperWinklerBeam 0 (1 / 3) (8 * Real.pi ^ 2)` has $\bar{\lambda} = 1/3$, first-Brillouin Floquet mode $(s, r)$ with $s = 2\pi i$ ($\Im(s)/\bar{\Omega} = 1/3 \in (0, 1/2)$) and $\bar{\lambda}$-periodic factor $r(\bar{x}) = [1, s, s^2, s^3]^\top$, and critical buckling mode $\cos(2\pi\bar{x})$ of exact minimal period $3\bar{\lambda} = 1$ (neither $\bar{\lambda}$- nor $2\bar{\lambda}$-periodic, matching `unmod_exists_bounded_periodic_sol_at_pCritUnmod`).
  - Repaired dichotomy: `ODE.periodic_floquetMode_of_im_div_rat` / `periodic_reBlochMode_of_mul_eq_div_nat` (rational case) and `pendulum_not_isPosPeriodic_hillSol_of_irrational` / `winkler_not_isPosPeriodic_hillSol_of_irrational` / `not_isPosPeriodic_reBlochMode_of_irrational` (irrational case).

### 5. Real Bloch Unit-Cell Reconstruction Formula (Appendix D.2, ll. 912–915)

- **Compiled source statement** (`mainPRL.tex`, Appendix D.2, ll. 912–915):
  $$\mathbf{u}(x) = \mathbf{u}^{\mathrm{Re}}(x^*) \sin(2\pi L^* \eta) + \mathbf{u}^{\mathrm{Im}}(x^*) \cos(2\pi L^* \eta), \qquad x^* = \frac{x}{L^*},\quad \eta = \left\lfloor \frac{x}{L^*} \right\rfloor.$$
- **Discrepancy**:
  From the Bloch periodicity condition $\mathbf{u}(x) = \Re\!\big(e^{i 2\pi \tilde{\nu} L^* \eta} (\mathbf{u}^{\mathrm{Re}}(x_{\mathrm{cell}}) + i\,\mathbf{u}^{\mathrm{Im}}(x_{\mathrm{cell}}))\big)$, the printed formula (i) omits the Bloch wavenumber $\tilde{\nu}$ in the trigonometric arguments $2\pi \tilde{\nu} L^* \eta$, (ii) swaps $\cos$/$\sin$ and flips the minus sign of $\Re((\cos\theta + i\sin\theta)(u^{\mathrm{Re}} + i u^{\mathrm{Im}}))$, and (iii) evaluates the unit-cell eigenmodes at the unbounded ratio $x^* = x / L^*$ rather than the cell-local coordinate $x_{\mathrm{cell}} = x - \eta L^* = L^* \mathrm{fract}(x/L^*) \in [0, L^*)$.
- **Witness & repair** (`Papers/arxiv_2509_01805/BlochStrip.lean`):
  `paperBlochReconstruction` formalizes the printed formula directly, and `paperReconstruction_not_blochPeriodic_example` witnesses both the pointwise discrepancy on a unit real eigenmode (`L^* = 1.5`, `ν̃ = 0`, `x = 1.5`) and explicit non-Bloch-periodicity of `paperBlochReconstruction` itself (failing `L^*`-periodicity and `IsBlochPerturbation` at `ν̃ = 0` for `(u^{Re}, u^{Im}) = (0, 1)` at `L^* = 1.5` and `(1, 0)` at `L^* = 1.25`), whereas `blochCellCoord`, `blochExtend`, `isBlochPerturbation_blochExtend`, `blochExtend_re_eq`, and `continuous_blochExtend` establish the repaired formula $\mathbf{u}^{\mathrm{Re}}(x_{\mathrm{cell}})\cos(2\pi \tilde{\nu} L^* \eta) - \mathbf{u}^{\mathrm{Im}}(x_{\mathrm{cell}})\sin(2\pi \tilde{\nu} L^* \eta)$ and prove global continuity under the Bloch boundary gluing condition.

### 6. Hill Harmonic-Balance Matrix and Expansion Typos (Appendix C, ll. 536, 538, 554)

- **Compiled source statements** (`mainPRL.tex`, Appendix C, ll. 536, 538, 554):
  1. The $h = 0$ balance line (l. 536) writes $r^2 J_{-2}$ instead of $J_{-2} r^2$.
  2. The $h = -1$ balance line (l. 538) writes $J_1 r^2$ instead of $J_1 r^{-2}$ (for $h = -1$ and $k = 1$, $h - k = -2$).
  3. The `(2, 2)` diagonal block of $\mathbf{H}$ in Eq. (48) (l. 554) writes $J_0 - 2\Omega\, I_n$, omitting the imaginary unit $i$.
- **Witnesses & repairs** (`Papers/arxiv_2509_01805/FloquetHill.lean`):
  `hillApply_five_modes_zero` and `source_erratum_hill_h0_order` formalize left matrix-vector multiplication $J_{-2} r^2$ and separate it from right multiplication; `hillApply_five_modes_neg_one` and `source_erratum_hill_hNeg1_index` formalize the exact $J_1 r^{-2}$ shift on `paperDampedPendulum 1`; `hillTruncMatrix_diagBlock_eq` and `source_erratum_hill_diag_missing_I` verify the diagonal block $J_0 - 2i\Omega I_n$ and prove it differs from $J_0 - 2\Omega I_n$ whenever $\Omega \neq 0$.
