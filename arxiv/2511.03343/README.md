# A Spectral Split-Step Padé Method for Guided Wave Propagation (`arXiv:2511.03343v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, spectral operators, perturbation Neumann
series, split-step Padé marching algorithm, starters, and ocean-acoustic sound speed profiles from
*A Spectral Split-Step Padé Method for Guided Wave Propagation* (`arXiv:2511.03343v1`).

## Source & Attribution

- **Title**: A Spectral Split-Step Padé Method for Guided Wave Propagation
- **Authors**: Daniel Walsken, Matthias Ehrhardt, and Pavel Petrov (also ordered Daniel Walsken,
  Pavel Petrov, Matthias Ehrhardt in the arXiv metadata and the preprint running head)
- **Copyright**: Copyright © 2025 Daniel Walsken, Matthias Ehrhardt, and Pavel Petrov (retained by
  the authors under CC BY 4.0; no explicit copyright macro appears in the compiled preprint source)
- **Source**: <https://arxiv.org/abs/2511.03343> (`arXiv:2511.03343v1`, submitted 2025-11-05; DOI:
  none supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any
  kind; see Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: `Papers/arxiv-2511.03343.lean`, all files under
  `Papers/arxiv-2511.03343/`, and `README.md` constitute an AI-generated Lean 4 formalization
  adapted from the source preprint by translating and formalizing its mathematical definitions,
  equations, algorithm, and proofs (and recording repairs for four source-equation discrepancies in
  `Errata.lean` and under `## Formalization Notes` below).
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalized Scope

All declarations live in `namespace Papers.arxiv_2511_03343` with zero `sorry`s:

- **2D Helmholtz factorization & Padé splitting** (Section 2, Eqs. (1), (3), (6)):
  pointwise and domain-wide 2D Helmholtz PDE (`iteratedDeriv`),
  one-way Banach-space parabolic factorization and exact exponential propagator (`exactPropagator`,
  semigroup laws, Cauchy uniqueness), concrete modal sine-wave solution (`helmholtzSineWave`), and
  parametric `[p/p]` partial-fraction step (`padeOperatorStep`, unique solvability, eigenmode
  spectrum), instantiated at `[1/1]` via Claerbout's wide-angle rational approximant
  (`pade11Rational`, unitarity on the real axis, and $O(x^3)$ asymptotic accuracy).
- **Continuous and discrete spectral operators** (Section 3, Subsection 3.1): uniform
  non-resonance bounds, $L^2$ Hilbert-basis inverse Helmholtz operators under periodic
  (`AddCircle H`, `fourierBasis`), homogeneous Dirichlet (`Ioo 0 H`, `dirichletSineBasis`), and
  homogeneous Neumann (`Ioo 0 H`, `neumannCosineBasis`) boundary conditions, the continuous
  $L^2(0, H)$ isovelocity one-way propagator `dirichletPropagator`, and exact unitary discrete
  realizations via `ZMod.unitaryDFT`, orthonormal DST-I (`Matrix.dstOneMatrix`), and orthonormal
  DCT-II (`Matrix.dctTwoMatrix`) that commute identically with grid sampling of
  $1 + \tilde{b}\partial_z^2$ on all resolved modes.
- **Neumann series & SSSP algorithm** (Section 3, Algorithm 1, Subsections 4.1–4.3): algebraic
  perturbation equivalence, contraction invertibility, geometric error bounds and operator-norm
  convergence (`neumannHelmholtzApprox`), alternating convergence sign and $M = 1$ over-correction
  for $a \ge 2$, range-independent and range-dependent Algorithm 1 marching (`ssspMarch`,
  `ssspMarchDependent`) converging to the exact Padé march as $M \to \infty$ in abstract Banach
  spaces, continuous $L^2(0, H)$, and discrete DST-I grids, concrete $L^2(0, 1)$ and discrete
  deep-water Munk-channel Claerbout `[1/1]` non-vacuity witnesses, and continuous and discrete
  noncommutativity proofs.
- **Starters & sound speed profiles** (Subsections 3.2, 4.1–4.2): homogeneous Dirichlet
  Sturm–Liouville eigenvalue problem (`IsSturmLiouvilleDirichletMode`), orthonormal isovelocity
  modes, boundary-preserving `normalModeStarter`, symmetry, smoothness, zero locus, and
  $L^2(\mathbb{R})$ membership of `greeneStarter`, monotonicity/extremal/perturbation bounds for
  `munkProfile` on $[0, 4000]$, and depth antisymmetry and sharp global amplitude bound
  $|c_m|/\sqrt{2 e \beta}$ for the synoptic eddy (`eddyProfile`, `table1TotalSpeed`).
- **Formalization notes** (`Errata.lean`): compiling genuine-carrier counterexamples and sharp
  repairs for four printed-equation discrepancies in `arXiv:2511.03343v1` (detailed under
  `## Formalization Notes` below). Numerical plots in Figures 1–3 of Section 4 and open-domain PML
  extensions mentioned in Section 5 are computational/outlook remarks.

## Module Correspondence

All references correspond to compiled TeX in `paper.tex`
(`arXiv:2511.03343v1`):

| Source section / topic | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2 (Eqs. (1)–(6)) | `Papers/arxiv-2511.03343/HelmholtzPade.lean` | `isHelmholtz2DSol`, `exactPropagator`, `eq_exactPropagator_of_hasDerivAt`, `helmholtzSineWave`, `padePartialFracRational`, `padeOperatorStep` |
| Section 2, Claerbout `[1/1]` wide-angle rational approximant | `Papers/arxiv-2511.03343/ClaerboutPade.lean` | `pade11B`, `pade11C`, `pade11D0`, `pade11D1`, `pade11Rational`, `norm_pade11Rational_real_eq_one`, `exp_sqrt_sub_pade11Rational_isBigO` |
| Section 2 Eq. (4), Section 3, Subsection 3.1 (Continuous $L^2$ BCs & propagator) | `Papers/arxiv-2511.03343/SpectralContinuous.lean` | `hilbertDiagOp`, `periodicHelmholtzInv`, `dirichletSineBasis`, `dirichletHelmholtzInv`, `neumannCosineBasis`, `neumannHelmholtzInv`, `dirichletPropagator` |
| Section 3 (Eqs. (9)–(10b)), Subsection 3.1 (DFT, DST-I, DCT-II) | `Papers/arxiv-2511.03343/SpectralDiscrete.lean` | `dftIsovelOp`, `dftIsovelInv`, `dftIsovelOp_periodicSample_eq_helmholtz`, `dstOneUnitary`, `dstIsovelOp`, `dstIsovelInv`, `dstIsovelOp_dirichletSample_eq_helmholtz`, `dctTwoUnitary`, `dctIsovelOp`, `dctIsovelInv` |
| Section 3 (Eqs. (12a)–(12b)), Subsection 4.1 (alternating sign & overshoot) | `Papers/arxiv-2511.03343/NeumannSeries.lean` | `neumannSeriesOp`, `neumannHelmholtzApprox`, `tendsto_neumannHelmholtzApprox`, `neumannSeriesOp_eigenmode_alternating`, `neumannSeriesOp_first_order_overshoot` |
| Section 3 (Algorithm 1) & Subsections 4.1–4.2 (Banach convergence) | `Papers/arxiv-2511.03343/SSSPAlgorithm.lean` | `ssspBranch`, `ssspStep`, `ssspMarch`, `ssspMarchDependent`, `exactPadeMarch`, `exactPadeMarchDependent`, `tendsto_ssspMarch`, `tendsto_ssspMarchDependent` |
| Section 3 (line 304) & Subsections 4.1–4.3 ($L^2$ & DST-I realizations, witnesses) | `Papers/arxiv-2511.03343/SSSPRealizations.lean` | `mulPotentialLp`, `tendsto_ssspMarch_dirichletLp`, `claerbout11_dirichletLp_witness`, `tendsto_ssspMarch_dst`, `tendsto_ssspMarchDependent_dst`, `claerbout11_dst_witness`, `exists_noncommute_dirichletHelmholtzInv`, `dstIsovelInv_noncommute_diag`, `dftIsovelInv_noncommute_diag` |
| Subsection 3.2 (Sturm–Liouville starter, Eq. (18)) | `Papers/arxiv-2511.03343/Starters.lean` | `IsSturmLiouvilleDirichletMode`, `isovelModeFun`, `isovelModeWavenumber`, `normalModeStarter`, `greeneStarter`, `memLp_greeneStarter` |
| Subsection 4.1 (Eq. (19)), Subsection 4.2 (Eq. (20), Table 1) | `Papers/arxiv-2511.03343/SoundSpeedProfiles.lean` | `munkProfile`, `munkProfile_le_on_Icc`, `deltaKSq_munkProfile_bounds`, `eddyProfile`, `eddyProfile2D`, `abs_eddyProfile_le`, `table1TotalSpeed_pos` |
| Verified equation discrepancies (Section 3, Eqs. (8), (9)–(10b); Subsection 3.2, Eqs. (17)–(18)) | `Papers/arxiv-2511.03343/Errata.lean` | `erratum1_isovelocity_counterexample`, `erratum2_dft_omitted_bTilde_counterexample`, `erratum3_sturmLiouville_literal_no_real_kappa`, `erratum4_greene_counterexample` |
| Paper umbrella export | `Papers/arxiv-2511.03343.lean` | Re-exports all ten modules above in `namespace Papers.arxiv_2511_03343` |

## Upstream Mathematical Foundations

The formalization builds on `Mathlib`, `TauCeti`, and existing reusable modules:
- `PaperLib.Analysis.Fourier.CosineSeries` (orthonormality and $L^2$ completeness of cosine
  modes) and `TauCeti.Analysis.Fourier.SineSeries` ($L^2$ completeness of sine modes);
- `PaperLib.Analysis.Fourier.CyclicPlancherel` (`ZMod.unitaryDFT`, `ZMod.dft`);
- `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian` (`Matrix.dstOneMatrix`) and
  `PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian` (`Matrix.dctTwoMatrix`);
- `TauCeti.MeasureTheory.Function.Lp.Multiplication` (`MeasureTheory.Lp.multiplicationOperator`).

## Formalization Notes

All references below are to compiled LaTeX strictly before `\end{document}` in
`paper.tex` (`arXiv:2511.03343v1`). Each entry records a minor
repairable statement discrepancy together with a compiling standard-Lean-axioms counterexample on
genuine mathematical carriers satisfying all standing assumptions of the paper and the
corresponding sharp repaired statement in `Papers/arxiv-2511.03343/Errata.lean`.

### 1. Isovelocity Operator Formula

- **Source location (`arXiv:2511.03343v1`)**: `paper.tex:275`, Section 3 (Eq. (8), isovelocity
  display equation immediately following Eq. (7b)).
- **Discrepancy**: After splitting $(1 + \tilde{b}_j \partial_z^2 + \tilde{b}_j \delta k^2(z))
  w_j(z) = u(r, z)$ as $(\hat{L}_j + \tilde{b}_j \delta k^2(z)) w_j(z) = u(r, z)$ in Eq. (7b),
  the isovelocity display equation prints
  $\hat{L}_j w_j(z) = (1 + \tilde{b}_j \delta k^2(z)) w_j(z) = v(z)$, substituting
  $\tilde{b}_j \delta k^2(z)$ in place of $\tilde{b}_j \partial_z^2$. In an isovelocity medium
  ($\delta k^2 = 0$), the literal printed right-hand side reduces to the identity map $w_j(z)$ and
  disagrees with $(1 + \tilde{b}_j \partial_z^2) w_j(z)$ on every Dirichlet or periodic eigenmode
  whenever $\tilde{b}_j \neq 0$.
- **Lean counterexample & repair (`Papers/arxiv-2511.03343/Errata.lean`)**:
  - `Papers.arxiv_2511_03343.isovelLiteralOp` vs `Papers.arxiv_2511_03343.isovelTrueOp`.
  - `Papers.arxiv_2511_03343.isovelLiteralOp_ne_isovelTrueOp_dirichlet` proves disagreement for
    every $H > 0$, $\tilde{b}_j \neq 0$, and mode $m \in \mathbb{N}$ at $z = H / (2(m + 1))$;
    `Papers.arxiv_2511_03343.erratum1_isovelocity_counterexample` exhibits a concrete witness on
    $H = 1$ using the $C^\infty$ Dirichlet mode `dirichletSineModeFun 1 0` (vanishing at $0$ and
    $1$) with both non-resonant $\tilde{b} = \mathrm{i}$ and $\tilde{b} = 1$.
  - Sharp repairs: `Papers.arxiv_2511_03343.isovelTrueOp_dirichletSineModeFun_eq` and
    `Papers.arxiv_2511_03343.isovelTrueOp_periodicModeFun_eq`.

### 2. Omitted $\tilde{b}_j$ Multiplier in the Discrete Fourier Transform Equations

- **Source location (`arXiv:2511.03343v1`)**: `paper.tex:279` and `paper.tex:286–287`, Section 3
  (Eqs. (9)–(10b)).
- **Discrepancy**: In the DFT frequency-domain equation and inverse operator formula, the
  coefficient $\tilde{b}_j = b_j / k_0^2$ is omitted from the $(\ell \cdot 2\mathrm{i}\pi / H)^2$
  term, printing $(1 + (\ell \frac{2\mathrm{i}\pi}{H})^2) (\bar{w}_j)_\ell = \bar{v}_\ell$ and
  $\hat{L}_j^{-1} v = \mathcal{F}^{-1}\{(1 + (\ell \frac{2\mathrm{i}\pi}{H})^2)^{-1}
  \mathcal{F}\{v\}\}$. The literal printed expression defines $(1 + \partial_z^2)^{-1}$ rather than
  $(1 + \tilde{b}_j \partial_z^2)^{-1}$, which matches the intended operator only when
  $\tilde{b}_j = 1$.
- **Lean counterexample & repair (`Papers/arxiv-2511.03343/Errata.lean`)**:
  - `Papers.arxiv_2511_03343.dftLiteralOp` / `Papers.arxiv_2511_03343.dftLiteralInv` vs
    `Papers.arxiv_2511_03343.dftIsovelOp` / `Papers.arxiv_2511_03343.dftIsovelInv`.
  - `Papers.arxiv_2511_03343.dftIsovelOp_eq_dftLiteralOp_iff` proves for every $N \ge 3$ and
    $H > 0$ that the literal and intended DFT operators agree if and only if $\tilde{b}_j = 1$;
    `Papers.arxiv_2511_03343.erratum2_dft_omitted_bTilde_counterexample` constructs an explicit
    counterexample on `EuclideanSpace ℂ (ZMod 4)` ($H = 1$, non-resonant $\tilde{b} = \mathrm{i}$)
    where the symbol, forward operator, sampled Helmholtz action, and inverse operator all differ.
  - Sharp repair: `Papers.arxiv_2511_03343.dftIsovel_nonresonant_repair` (two-sided
    invertibility, grid commutation with `isovelTrueOp`, and the explicit `ZMod.dft` formula
    `dftIsovelInvVec`).

### 3. Sturm–Liouville Eigenvalue Sign in the Normal-Mode Starter

- **Source location (`arXiv:2511.03343v1`)**: `paper.tex:370`, Subsection 3.2 ("Initial
  Conditions", Eq. (17)).
- **Discrepancy**: The depth Sturm–Liouville problem for the normal-mode functions $\Psi_m$ and
  horizontal wavenumbers $\kappa_m$ is printed as
  $\partial_z^2 \Psi_m + [k^2(z) + \kappa^2] \Psi_m = 0$ with $+\kappa^2$. Separating variables
  $u(r, z) = e^{\mathrm{i}\kappa r} \Psi(z)$ in the 2D Helmholtz equation (Eq. (1),
  $\partial_r^2 u + \partial_z^2 u + k^2(z) u = 0$) yields $\partial_r^2 u = -\kappa^2 u$ and
  hence $\partial_z^2 \Psi_m + [k^2(z) - \kappa_m^2] \Psi_m = 0$. Under the printed $+\kappa^2$
  sign, no propagating isovelocity Dirichlet mode with $(m + 1)\pi / H < k_0$ admits a real
  wavenumber $\kappa$.
- **Lean counterexample & repair (`Papers/arxiv-2511.03343/Errata.lean`)**:
  - `Papers.arxiv_2511_03343.IsSturmLiouvilleDirichletLiteral` vs
    `Papers.arxiv_2511_03343.IsSturmLiouvilleDirichletMode`.
  - `Papers.arxiv_2511_03343.not_isSturmLiouvilleDirichletLiteral_isovelModeFun` proves that for
    any $H > 0$, $k_0 > 0$, and propagating mode $(m + 1)\pi / H < k_0$, no real $\kappa$ satisfies
    the literal $+\kappa^2$ equation on `isovelModeFun H m`;
    `Papers.arxiv_2511_03343.erratum3_sturmLiouville_literal_no_real_kappa` verifies this on the
    benchmark deep-water parameters ($H = 4000\;\mathrm{m}$, $f = 100\;\mathrm{Hz}$,
    $c = 1500\;\mathrm{m\,s}^{-1}$), where `isovelModeFun 4000 0` and
    `isovelModeWavenumber k₀ 4000 0` solve `IsSturmLiouvilleDirichletMode` and generate a global
    2D Helmholtz solution `helmholtzSineWave`.
  - Sharp repair: `Papers.arxiv_2511_03343.sturmLiouvilleDirichlet_helmholtz_repair`.

### 4. Linear Exponent in Greene's Source Starter

- **Source location (`arXiv:2511.03343v1`)**: `paper.tex:381`, Subsection 3.2 ("Initial
  Conditions", Eq. (18)).
- **Discrepancy**: Greene's analytical starter is printed as
  $u(r_0, z) = \sqrt{k_0}\,[1.4467 - 0.4201\, k_0^2 (z - z_s)^2]\,
  \exp\!\bigl(-\frac{k^2(z - z_s)}{3.0512}\bigr)$, omitting the square on $(z - z_s)$ in the
  exponential (and the subscript on $k_0$). Without squaring $(z - z_s)$, the function is not
  Gaussian: for every $k_0 > 0$, it diverges in modulus as $z \to -\infty$, breaks reflection
  symmetry about $z_s$, and fails to belong to $L^2(\mathbb{R})$.
- **Lean counterexample & repair (`Papers/arxiv-2511.03343/Errata.lean`)**:
  - `Papers.arxiv_2511_03343.greeneStarterLiteral` vs `Papers.arxiv_2511_03343.greeneStarter`.
  - `Papers.arxiv_2511_03343.tendsto_abs_greeneStarterLiteral_atBot`,
    `Papers.arxiv_2511_03343.greeneStarterLiteral_not_symm_exists`, and
    `Papers.arxiv_2511_03343.not_memLp_greeneStarterLiteral` establish all three failures for
    every $k_0 > 0$ and $z_s \in \mathbb{R}$;
    `Papers.arxiv_2511_03343.erratum4_greene_counterexample` specializes this to the benchmark
    parameters ($f = 100\;\mathrm{Hz}$, $c = 1500\;\mathrm{m\,s}^{-1}$, $z_s = 1100\;\mathrm{m}$).
  - Sharp repair: `Papers.arxiv_2511_03343.greeneStarter_symm_and_memLp` (exact reflection
    symmetry about $z_s$ and $L^2(\mathbb{R})$ membership for the quadratic-exponent starter).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2511_03343
```
