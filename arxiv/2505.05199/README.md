# Integrability and Chaos via Fractal Analysis of Spectral Form Factors (`arXiv:2505.05199v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, consequences, counterexample
constructions, and appendix proofs of:

> Lorenzo Campos Venuti, Jovan Odavić, and Alioscia Hamma, *Integrability and Chaos via fractal
> analysis of Spectral Form Factors: Gaussian approximations and exact results*,
> `arXiv:2505.05199v3` (*Phys. Rev. E* 113, 044128 (2026), DOI: `10.1103/5xw1-x4kh`).

## Formalization Notes

Source: Lorenzo Campos Venuti, Jovan Odavić, and Alioscia Hamma, *Integrability and Chaos via
fractal analysis of Spectral Form Factors: Gaussian approximations and exact results*,
`arXiv:2505.05199v3` (DOI: `10.1103/5xw1-x4kh`, *Phys. Rev. E* 113, 044128 (2026)), compiled file
`SFF_v5.tex`.

1. **Appendix D, unnumbered Lemma (`SFF_v5.tex`, lines 1119–1124) — affine vs. linear independence over `ℚ`.**
   - **Source statement**: For pairwise distinct real numbers $\{E_n\}_{n=1}^D$, the unnumbered
     Lemma in Appendix D states that $\{E_n\}_{n=1}^D$ satisfy the non-degeneracy condition at
     order $M$ (`eq:M-ND`) for every $M \in \mathbb{N}$ if and only if $\{E_n\}_{n=1}^D$ are
     linearly independent over $\mathbb{Q}$.
   - **Analysis**: The $\Leftarrow$ implication holds
     (`Papers.arxiv_2505_05199.isNonDegenerateAtOrder_of_linearIndependent`). In the proof of
     the $\Rightarrow$ implication (`SFF_v5.tex`, lines 1135–1145), given an integer relation
     $\sum_{k=1}^D m_k E_k = 0$ with $m_k \in \mathbb{Z}$, defining $n_k^\alpha = \max(m_k, 0)$
     and $n_k^\beta = \max(-m_k, 0)$ yields tuples $\alpha$ of length $\sum_{k=1}^D n_k^\alpha$
     and $\beta$ of length $\sum_{k=1}^D n_k^\beta$. Invoking $M$-order non-degeneracy requires
     both tuples to have the same length $M$, which holds if and only if $\sum_{k=1}^D m_k = 0$.
     Equivalently, adding a uniform energy shift $E_k \mapsto E_k + c$ preserves equal-length sum
     equalities $\sum_{j=1}^M E_{\alpha_j} = \sum_{j=1}^M E_{\beta_j}$ at every order $M$.
   - **Counterexample**: `Papers.arxiv_2505_05199.counterexample_appendix_D_lemma` in
     `Papers/arxiv_2505_05199/NonDegeneracyMoments.lean` exhibits the strictly increasing positive
     spectrum $E = (1, 2)$ (`D = 2`), which satisfies `IsNonDegenerateAtOrder E M` for every
     $M \in \mathbb{N}$ while satisfying $2 E_1 - E_2 = 0$, so $E$ is not linearly independent over
     $\mathbb{Q}$.
   - **Amended equivalence**:
     `Papers.arxiv_2505_05199.forall_isNonDegenerateAtOrder_iff_affineIndependent` (and
     `forall_pos_isNonDegenerateAtOrder_iff_affineIndependent`) in
     `Papers/arxiv_2505_05199/NonDegeneracyMoments.lean` proves the sharp characterization
     `(∀ M : ℕ, IsNonDegenerateAtOrder E M) ↔ AffineIndependent ℚ E`. Theorem 4 (`thm:moments`,
     `SFF_v5.tex`, lines 653–668) assumes non-degeneracy at order $p$ directly and is unaffected.

2. **Appendix C, intermediate polar probability display (`SFF_v5.tex`, line 1081) — typographical exponent.**
   - **Source display**: Immediately after deriving the limiting isotropic Gaussian density
     $\frac{1}{h\pi} e^{-\|\boldsymbol{x}\|^2 / h}$ for $W_{s+h}^N - W_s^N$ (`SFF_v5.tex`,
     line 1077), the radial integral on line 1081 prints $\frac{2\pi}{h\pi} \int_0^\rho dr\, r
     e^{-r^4 / h}$ with a quartic exponent $r^4$ in place of the quadratic exponent $r^2$, before
     rescaling $s = 2 s'$ to recover Eq. (`eq:conditionb`) (`SFF_v5.tex`, line 599), where the
     quadratic exponent $\exp(-r^2 / (2h))$ is stated accurately.
   - **Counterexample and amended identity**:
     `Papers.arxiv_2505_05199.counterexample_appendix_C_polar_integral` (together with
     `planarGaussian_closedBall_eq_integral`) in `Papers/arxiv_2505_05199/WienerProcess.lean`
     verifies for the limiting increment distribution `planarGaussian (1 / 2)` at $h = 1, \rho = 1$
     that `(planarGaussian (1 / 2) : Measure ℂ) {z | ‖z‖ ≤ 1}` equals
     `ENNReal.ofReal (2 * ∫ r in 0..1, r * Real.exp (-r ^ 2))` and is strictly unequal to
     `ENNReal.ofReal (2 * ∫ r in 0..1, r * Real.exp (-r ^ 4))`.

3. **Section IV, finite-temperature Remark (`SFF_v5.tex`, lines 729–736; Appendix F, line 1337) — missing centering shift and spectrum-dependent variance.**
   - **Source statement**: Following Theorem 5 ($\beta = 0$, `SFF_v5.tex`, lines 707–727), the
     unnumbered Remark states that for $\beta \neq 0$, assuming Eq. (`eq:generic_integrable`), the
     same uncentered random variable $Y = \ln|\chi(t)|^2 / \sqrt{\sum_{j=1}^{L_B} g_j^2}$ still
     converges in distribution to $\mathsf{N}(0, \sigma)$ for a $\beta$-dependent variance $\sigma$.
   - **Analysis**: From the partition-function product factorization $Z(\beta + it) = e^{-(\beta + it)E_0}
     \prod_{j=1}^{L_B} (1 + e^{-(\beta + it)\varepsilon_j})^{g_j}$, each distinct mode has
     torus-averaged log expectation $\int \ln|1 + e^{-a - 2\pi i \theta}|^2\,d\theta = 2 \max(-a, 0)$
     (`Papers.arxiv_2505_05199.integral_logThermalFactor_eq_two_mul_max`), giving a total mean
     drift $-2\beta E_0 + 2 \sum_{j=1}^{L_B} g_j \max(-\beta\varepsilon_j, 0)$ (`freeFermionThermalCenter`).
     Whenever $E_0 \neq 0$ or $\beta\varepsilon_j < 0$, the uncentered ratio $Y$ can drift away from
     $0$ (even to $+\infty$). Moreover, the centered single-mode variance equals
     $2\,\mathrm{Li}_2(e^{-2|\beta\varepsilon_j|})$ (`freeFermionThermalVariance`, proved via
     `integral_centeredLogThermalFactor_sq`), so the normalized variance depends on the full
     spectrum $\{\varepsilon_j\}$ as well as $\beta$, requiring an explicit limiting variance
     $\sigma^2 \ge 0$.
   - **Counterexample**: `Papers.arxiv_2505_05199.counterexample_finite_temp_free_fermion_remark`
     in `Papers/arxiv_2505_05199/FreeFermionsThermal.lean` constructs $\beta = 1$, $E_0 = 0$,
     $L_B(n) = n + 1$, $g_j = 1$, and $\mathbb{Q}$-linearly independent energies
     $\varepsilon_j = -\log(p_j)$ satisfying Eq. (`eq:generic_integrable`), for which
     $Y \ge 2(\ln 2) n / \sqrt{n + 1} \to +\infty$ everywhere on $\mathbb{R}$ and on
     $\mathbb{T}^{n+1}$, so neither the torus laws nor any finite-time window laws converge to
     `gaussianReal 0 v` for any $v \ge 0$.
   - **Formalized statement**: `Papers.arxiv_2505_05199.thm_free_fermion_finite_temp` in
     `Papers/arxiv_2505_05199/FreeFermionsThermal.lean` proves the centered finite-$\beta$
     Gaussian CLT for arbitrary Hermitian free-fermion Hamiltonians under Eq. (`eq:generic_integrable`)
     together with convergence of the normalized dilogarithm variance to $\sigma^2 \ge 0$.

4. **Appendix B, finite-`n` Kluyver–Bessel PDF display (`SFF_v5.tex`, lines 1024–1032) — variable mismatch and nonzero-weight conditions.**
   - **Source statement**: Under independent energies, Appendix B states the exact CDF
     $\mathrm{Prob}(|Z_n|^2 < r^2) = \int_0^\infty d\rho\, r J_1(r\rho) \prod_{j=1}^n J_0(d_j\rho)$
     (`SFF_v5.tex`, line 1024), substitutes $s = r^2$, differentiates with respect to $s$, and
     prints $P_{|Z_n|^2}(r) = \frac{1}{2}\int_0^\infty d\rho\,\rho J_0(\sqrt{s}\,\rho)
     \prod_{j=1}^n J_0(d_j\rho)$ (`SFF_v5.tex`, line 1029).
   - **Analysis**: Line 1029 leaves $r$ on the left-hand side while evaluating the integral at
     $\sqrt{s}$ on the right-hand side; the Lebesgue density of $|Z_n|^2$ in the squared variable
     $s$ is $\frac{1}{2}\int_0^\infty d\rho\,\rho J_0(\sqrt{s}\,\rho)\prod_{j=1}^n J_0(d_j\rho)$.
     In addition, absolute Lebesgue integrability on $(0, \infty)$ holds once at least $2$ weights
     $d_j$ are nonzero for the CDF integrand (`integrableOn_kluyverBesselCDF`) and once at least
     $4$ weights $d_j$ are nonzero for the PDF integrand (`integrableOn_kluyverBesselPDF`). For
     $n = 1$, $|Z_1| = |d_1|$ is constant, so $|Z_1|^2$ has a Dirac mass rather than a Lebesgue
     density.
   - **Counterexample and sharpness**: `Papers.arxiv_2505_05199.counterexample_appendix_B_pdf_variable`
     in `Papers/arxiv_2505_05199/FiniteNBessel.lean` verifies for $d = (1, 1, 1, 1)$ that the
     true density `kluyverBesselPDF d s` vanishes on $(16, 25)$ and gives positive mass to $(4, 9)$
     and $(4, 5)$, giving a counterexample to the mismatched $s = r^2$ substitution on $(4, 5)$, while
     `Papers.arxiv_2505_05199.not_hasPDF_torusWalk_norm_sq_one` proves for $d = (1)$ that the
     law of $|Z_1|^2$ equals `Measure.dirac 1` and fails `HasPDF`.
   - **Verified statements**: `Papers.arxiv_2505_05199.torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF`,
     `tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF`, and
     `map_norm_sq_torusLaw_torusWalk_eq_withDensity` in `Papers/arxiv_2505_05199/FiniteNBessel.lean`.

5. **Minor typographical slips in intermediate derivation displays (`SFF_v5.tex`, lines 1003, 1014, 1310).**
   - `SFF_v5.tex`, line 1003: prints $e^{i\boldsymbol{k}\cdot\boldsymbol{x}}$ in the Fourier
     inversion integral for $P_Y(\boldsymbol{y})$ instead of $e^{i\boldsymbol{k}\cdot\boldsymbol{y}}$
     (the exact density is verified in `GaussianConsequences.stdComplexGaussianMeasure_eq_withDensity`).
   - `SFF_v5.tex`, line 1014: prints $e^{-\|\boldsymbol{y}\|^2}$ inside the radial integral over
     $\rho$ instead of $e^{-\rho^2}$ (the $\mathsf{Exp}(1)$ pushforward is verified in
     `GaussianConsequences.map_norm_sq_stdComplexGaussian`).
   - `SFF_v5.tex`, line 1310: prints $(g_j)^2$ in the numerator of $S_p^{L_B}$ instead of
     $(g_j)^p$ matching $\lim_{L\to\infty} S_p^L = 0$ ($\forall p > 2$) on line 1315
     (`Defs.integrableLyapunovRatio` uses exponent $p$).

## Source & Attribution

- **Title**: *Integrability and Chaos via fractal analysis of Spectral Form Factors: Gaussian approximations and exact results*
- **Author(s)**: Lorenzo Campos Venuti, Jovan Odavić, Alioscia Hamma
- **Copyright**: Copyright © 2026 Lorenzo Campos Venuti, Jovan Odavić, Alioscia Hamma (retained under CC BY 4.0; the source manuscript also notes image-processing functionality provided by `© Mathematica software`).
- **Source**: https://arxiv.org/abs/2505.05199 (`arXiv:2505.05199v3`); DOI: https://doi.org/10.1103/5xw1-x4kh; *Phys. Rev. E* 113, 044128 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2505.05199v3`. Mathematical statements and proofs were translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical results in this directory are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses:

- **Section II & Appendix A (Ensemble vs. infinite-time averages)**: Spectral resolution of
  finite-dimensional Hamiltonians $H = \sum_{j=1}^{N_B} E_j \Pi_j$ and trace amplitudes
  $\chi(t) = \mathrm{tr}(\rho e^{-itH})$, canonical ascending-eigenvalue block diagonalization of
  Hermitian matrices, almost-sure $\mathbb{Q}$-linear independence under Lebesgue-absolutely
  continuous eigenvalue distributions, Riemann–Lebesgue decay of off-diagonal ensemble oscillations,
  and Theorem 1 (`thm_commutativity`, `thm_commutativity_hamiltonian`,
  `thm_commutativity_hamiltonian_infTemp`).
- **Section II & Appendix B (Kronecker–Weyl equidistribution, Lyapunov CLT, consequences, and exact finite-`n` laws)**:
  Continuous-time Kronecker–Weyl ergodic theorem on `UnitAddTorus (Fin N)`, equivalence of Lyapunov
  weight conditions across exponents $q > 1$, exact Bessel $J_0$ characteristic function and
  cumulant bounds, Theorem 2 (`thm_CLT_lyapunovplus`, `thm_CLT_lyapunovplus_of_linearIndependent`,
  and the general `IsGaussian` converse `thm_CLT_lyapunovplus_converse_of_isGaussian`), consequences
  (i)–(v) ($\mathsf{Exp}(1)$ law of $|Y_n|^2$, factorial moments $q!$, canonical Rayleigh law
  `ProbabilityTheory.rayleighMeasure (1 / √2)` of $|Y_n|$ with moments $\Gamma(1 + q/2)$, unscaled
  Gaussian/exponential densities, and equal-weight $d_j = 1$ scaling), Lyapunov violation regimes
  (a) finitely supported weights and (b) power-law weights $d_j = (j/n)^{-\alpha}$ ($\alpha > 1/2$)
  converging to $\zeta(2q\alpha)/\zeta(2\alpha)^q$, and exact finite-$n$ Kluyver–Bessel CDF
  ($\ge 2$ nonzero weights) and PDF ($\ge 4$ nonzero weights; see `## Formalization Notes` for the Appendix B
  variable mismatch and $n = 1$ Dirac boundary).
- **Section II & Appendix C (Functional convergence to planar Wiener measure)**: Independent
  increments on the torus, stationary isotropic Gaussian increment limits and polar CDF formula
  (`eq:conditionb`), finite-dimensional distribution convergence, sub-Gaussian modulus-of-continuity
  tightness via Ottaviani's maximal inequality, and Theorem 3 (`thm_wiener_functional`,
  `thm_wiener_functional_standard`, `thm_wiener_of_linearIndependent`) establishing weak convergence
  in `ProbabilityMeasure C(unitInterval, ℂ)` to `planarWienerMeasure`.
- **Section III & Appendices D–E (Non-degeneracy and exact SFF moments)**: Bosonic occupation
  numbers, monotonicity of $M$-order non-degeneracy, sharp characterization of all-order
  non-degeneracy via `AffineIndependent ℚ` (see `## Formalization Notes` for the Appendix D Lemma discrepancy),
  exact multinomial SFF moment formula (`thm_moments_formula`), modified Bessel $I_0$ generating
  function $B(z) = \overline{I_0(2|\chi(t)|\sqrt{z})} = \prod_i I_0(2 d_i \sqrt{z})$, exact
  moment-cumulant recursion (`thm_moments_recursion`, `thm_moments`), explicit closed forms for
  $a_1,\dots,a_5$ and $I_1,\dots,I_5$, and the asymptotic Gaussian limit $I_m / X_1^m \to m!$.
- **Section IV & Appendices F–G (Integrable free-fermion models at $\beta = 0$ and $\beta \neq 0$)**:
  Partition-function factorization on $2^L$-dimensional Hilbert spaces and arbitrary Hermitian
  free-fermion Hamiltonians, exact Beta/Gamma fractional moments and non-degenerate average walk size
  $(4/\pi)^L$, log-sine moments matching $\mathrm{Var}(\mathsf{Unif}(0, 2\pi]) = \pi^2/3$, Theorem 5
  (`thm_free_fermion_gaussian`, `thm_free_fermion_logNormal`, `thm_free_fermion_hamiltonian`)
  proving weak convergence to $\mathsf{N}(0, \pi^2/3)$ and $\mathsf{LogNormal}(0, \pi^2/3)$,
  Theorem 6 (`thm_moments_free`, `thm_moments_free_hamiltonian`) proving
  $\overline{|\chi(t)|^{2M}} = \prod_j \binom{2 g_j M}{g_j M}$, and exact finite-temperature
  ($\beta \neq 0$) analysis (`counterexample_finite_temp_free_fermion_remark` refuting the
  uncentered/spectrum-independent Remark, and `thm_free_fermion_finite_temp` proving the repaired
  centered CLT with dilogarithm variance $2\,\mathrm{Li}_2(e^{-2|\beta\varepsilon_j|})$).

Numerical finite-size diagonalizations, histograms, and box-counting regressions discussed in
Section V and Appendix H (for the $L \le 14$ XXZ+NNN spin chain, XY chain, and $N_{\mathrm{majo}} =
18$ SYK-4 model), together with the motivating physical conjecture on the frontier Hausdorff
dimension of chaotic many-body Hamiltonians, are empirical/heuristic discussions rather than proved
mathematical statements in the source paper.

## Module Map

- `Papers/arxiv_2505_05199.lean` — Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2505_05199/Defs.lean` — Core definitions: `sffAmplitude`, `sff`, spectral-projector
  trace bridge, `HasTimeAvg` / `timeAvg`, planar walk positions and scales, Lyapunov ratios,
  `IsNonDegenerateAtOrder`, `occupationNumber`, torus flows/laws, `TauCeti.Probability.uniformMeasure`
  time windows, and `stdComplexGaussian`.
- `Papers/arxiv_2505_05199/HermitianSpectrum.lean` — Canonical ascending-eigenvalue block spectral
  resolution $H = \sum_{j=1}^{N_B} E_j \Pi_j$ and trace-exponential identities for Hermitian
  matrices.
- `Papers/arxiv_2505_05199/KroneckerWeyl.lean` — Infinite-time-average calculus, Kronecker–Weyl
  equidistribution on `UnitAddTorus (Fin N)`, weak convergence of `timeWindowLaw` to `torusLaw`, and
  singular cutoff extension.
- `Papers/arxiv_2505_05199/Commutativity.lean` — Theorem 1 (`thm_commutativity`,
  `thm_commutativity_hamiltonian`, `thm_commutativity_hamiltonian_infTemp`) and Appendix A.
- `Papers/arxiv_2505_05199/GaussianCLT.lean` — Lyapunov exponent equivalence, Bessel $J_0$
  characteristic function and cumulant bounds, and Theorem 2 (`thm_CLT_lyapunovplus` and converses).
- `Papers/arxiv_2505_05199/GaussianConsequences.lean` — Consequences (i)–(v) of Theorem 2
  ($\mathsf{Exp}(1)$, factorial moments, canonical Rayleigh law, unscaled densities, equal weights)
  and Lyapunov violation examples (a) and (b).
- `Papers/arxiv_2505_05199/FiniteNBessel.lean` — Appendix B exact finite-$n$ Kluyver–Bessel CDF
  and PDF formulas, Bessel $O(|x|^{-1/2})$ decay via Liouville energy, variable-mismatch
  counterexample, and $n = 1$ no-density theorem.
- `Papers/arxiv_2505_05199/NonDegeneracyMoments.lean` — Appendix D non-degeneracy analysis and
  counterexample, Theorem 4 (`thm_moments`), Bessel $I_0$ generating function, explicit moments
  $I_1$–$I_5$, and Gaussian factorial moment asymptotics.
- `Papers/arxiv_2505_05199/WienerProcess.lean` — Theorem 3 (`thm_wiener_functional`,
  `thm_wiener_functional_standard`, `thm_wiener_of_linearIndependent`), independent increments,
  polar Gaussian CDF, FDD convergence, and sub-Gaussian path tightness.
- `Papers/arxiv_2505_05199/FreeFermions.lean` — Free-fermion partition function and arbitrary
  Hermitian Hamiltonian bridges, fractional moments and $(4/\pi)^L$ walk size, Theorem 5 (Gaussian
  and log-normal limit laws), and Theorem 6 (exact central-binomial product moments).
- `Papers/arxiv_2505_05199/FreeFermionsThermal.lean` — Finite-temperature ($\beta \neq 0$) exact
  Haar mean and dilogarithm variance, §IV Remark counterexample, centered CLT for arbitrary Hermitian
  free-fermion Hamiltonians, and non-diagonal Hermitian witness.
- `Papers/arxiv_2505_05199/Witnesses.lean` — Explicit prime-logarithm $\mathbb{Q}$-independent
  spectra and non-degenerate intended-domain witnesses instantiating Theorems 1–6 (with
  $x$-dependent non-commuting projectors and non-diagonal Hermitian free-fermion Hamiltonians) and
  the finite-$n$ Kluyver–Bessel formulas.
- `## Formalization Notes` — Statement discrepancies and formalization notes for
  Appendix D, Appendix C, §IV finite-temperature Remark, Appendix B, and minor derivation typos.
