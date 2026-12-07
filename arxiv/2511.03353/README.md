# Local Universal Optimality of the Hexagonal Lattice (`arXiv:2511.03353v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Leblé, *The hexagonal lattice is universally locally optimal*
(`arXiv:2511.03353v1`).

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in
`localopt_with_CM_all.tex` are formalized inside
`namespace Papers.arxiv_2511_03353` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s.

## Main Results & Source Notes

- **Theorem 1** (`theo:Local1`): `hexagonal_local_optimal_gaussian` and the compact-uniform
  version `hexagonal_local_optimal_gaussian_compact` (`MainResults.lean`).
- **Theorem 2** (`theo:Family`): `hexagonal_local_optimal_cmsd` (for any completely monotonic
  function of square distance) and `hexagonal_uniform_local_optimal_cmsd` (uniform over families
  satisfying `(condiF)`) (`MainResults.lean`).
- **Riesz power-law potentials** (`eq:Ws`, Section 1.2): explicit Bernstein density
  `bernsteinMeasure_rieszPot`, infinite-energy threshold for $s \le 2$
  (`configEnergy_rieszPot_eq_top_of_le_two`), local optimality (`hexagonal_local_optimal_riesz`),
  and compact-uniform local optimality on $(2, \infty)$ (`hexagonal_local_optimal_riesz_compact`)
  (`RieszPotentials.lean`).
- **Source discrepancies**: Three minor local discrepancies in `arXiv:2511.03353v1` (Claim C.2
  constant `48`, the missing factor `u` in `(TwoInteg)`, and the limit-existence claim in
  Appendix A) are formally disproved and amended without affecting any main theorem;
  see [Formalization Notes](#formalization-notes). In addition, the display of Claim 3.10
  (`claim:epsilon_smallapha`, `localopt_with_CM_all.tex:1295`) prints $e^{-\pi r_\star^2/(2\alpha)}$
  where its proof (`L1307`, `L1312`) and Step 3 (`L1326`) derive and use $\alpha^{-1}$ (and
  `L1346` prints $\alpha^{-1}$ in the denominator comparison where $e^{-\pi r_\star^2/\alpha}$
  is intended); `integral_small_alpha_cmsd_lb` and `cmsdCore_le_threshold` formalize the exact
  proof-intended bounds.

## Module Map

Exported via `Papers/arxiv-2511.03353.lean`:

| Module | Contents (Paper Correspondence) |
| --- | --- |
| `HexagonDesign.lean` | Spherical 2-designs (`eq:2design`), regular hexagon 2/4/5-design moments (`rem:5design`), cosine weights $w_s(k)$ (`def:wsu`), Appendix B geometric inequality (`lem:geomwk`, `eq:w12314`), unit-vector optimization (`claim:muak`), Taylor and cosine chord bounds. |
| `Defs.lean` | Hexagonal lattice $A_2$ (covolume 1), dual lattice $\widehat{A}_2$, Voronoi cells $\mathcal{H}$ and $\Omega$, first shells, perturbations, configuration energy $E_f$ (`def:Ef`), Gaussian and Riesz potentials, c.m.s.d. potentials and canonical Bernstein measure $W_f$ (`def:muf`). |
| `PsiNumeric.lean` | Appendix C numerical parameters ($\bar{\alpha} = 0.552$, $\mu_\star = 2.73$, $\hat{\mu} = 1.5$), rational brackets, and scalar numerical inequalities for Lemmas C.4, C.5, C.12, and C.13. |
| `PeriodicEnergy.lean` | Density 1 (`eq:density`), discrete torus, lattice DFT and Plancherel identity (`Fourier_Lattice`, `eq:Plancherel`), relative displacement measures $Q_x$ (`def:Px`), centeredness (`rem:alwayscentered`), periodic energy formula (`eq:Ef_Periodic`). |
| `PeriodicDesign.lean` | Periodic 2-design inequality (`prop:Random2design`), square-lattice counterexample (`rem:squarelattice`), first-shell size `FS(p)` (`def:FS`), higher-shell displacement bound (`claim:HigherComparedToSS`). |
| `GaussianMixture.lean` | Remark 1.1 (`rem:integrability`), counterexample to `(TwoInteg)` (`twoInteg_rhs_counterexample`) and exact Tonelli identity (`lintegral_mul_cmsd_eq`), Gaussian-mixture Fubini identity for periodic perturbations (Section 3.3). |
| `PeriodicApproximation.lean` | Lemma 2.1 (`lem:Station`, Appendix A) proved directly for `liminf` energy (`exists_periodic_configEnergy_le`), plus counterexample to Appendix A limit existence (`appendixA_lim_exists_counterexample`). |
| `MatrixMeasure.lean` | Autocorrelation $R_x$ and covariance $C_x$, positive semidefinite matrix measures, trace measure and trace derivative, explicit Borel-measurable $2 \times 2$ spectral diagonalization. |
| `SpectralMeasure.lean` | Lemma 2.4 (`lem:spectral_measure`) via Bochner's theorem and explicit periodic spectral measure, Lemma 2.6 (`lem:RRORRxIntomegacarre`), spectral size `SM(p)` (`def:SM`), and Section 3.2 Step 3 Poisson identity `mainLow_eq_integral_psiDualSum`. |
| `LatticeSumLargeAlpha.lean` | Lattice sums $\Psi_{\alpha, v}$ and $\widehat{\Psi}_{\alpha, v}$, 2D Gaussian and Hessian Poisson summation, Claim C.2 counterexample (`wsufirstshell_counterexample`) and sharp $\frac{81}{2}$ lower bound (`sum_firstDualShell_shellCosWeight_ge`), Lemma C.1 (`210large`). |
| `LatticeSumFirstShell.lean` | First-shell small-$\alpha$ analysis in Appendix C: Claim C.3 (`claim:uvlarge`), Lemma C.4 (`lem:pialphauverysmall`), and Lemma C.5 (`lem:uvsmallularge`, including Claims C.7–C.11). |
| `LatticeSumSmallAlpha.lean` | Higher-shell small-$\alpha$ Lemmas C.12–C.13 (`lem:HigherShellsusmall`, `lem:HigherShellsularge`) and Proposition 2.12 (`prop:minimality`) on $(A_2, \mathcal{H})$ and $(\widehat{A}_2, \Omega)$. |
| `GaussianLargeAlpha.lean` | Section 3.1: Claim 3.4 (`claim:AlphaLargeFirstShell`), Claim 3.5 (`RoughLBx`), and Lemma 3.2 (`lem:largealpha`, `exists_large_alpha_bounds`). |
| `GaussianSmallAlphaBounds.lean` | Section 3.2 Steps 1–6: `exists_mainLow_coercive`, reverse comparison `spectralSize_le_firstShellSize`, cubic Gaussian Taylor bound, and Claim 3.8 (`claim:highLayers`, `highLayers_lb`). |
| `GaussianSmallAlpha.lean` | Section 3.2 Steps 7–8: uniform lattice tail and low-layer moment estimates and Lemma 3.3 (`lem:smallalpha`, `exists_small_alpha_bounds`). |
| `MainResults.lean` | Proposition 3.1 (`prop:Gaussian_Quantitative`), Theorem 1 (`theo:Local1`), Section 3.3 Claims 3.9–3.10 & Step 3 (`LBFamily`), and Theorem 2 (`theo:Family`, single and uniform). |
| `RieszPotentials.lean` | Riesz Bernstein measure (`eq:Ws`), infinite energy for $s \le 2$, local and compact-uniform optimality for Riesz potentials, and joint non-vacuity checks. |

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`localopt_with_CM_all.tex` (`arXiv:2511.03353v1`, Thomas Leblé,
*The hexagonal lattice is universally locally optimal*). All three discrepancies are local and
repairable: each is accompanied by a formally proved counterexample under standard Lean axioms
together with the sharp amended statement used to prove every downstream result.

### 1. Constant `48` in Claim C.2 (`wsufirstshell`)

- **Location**: `localopt_with_CM_all.tex:1602-1615` (`arXiv:2511.03353v1`), Claim C.2
  (`wsufirstshell`).
- **Note**: The paper claims that for every $u \in \mathcal{H}$ (the Voronoi cell of
  $A_2$) and $S^\star$ the first shell of the dual lattice $\widehat{A}_2$,
  $$\sum_{s \in S^\star} w_s(u) \ge 48 r_\star^2 |u|^2,$$
  by asserting $|u \cdot s| \le \frac{1}{2}$ for all $u \in \mathcal{H}$ and $s \in S^\star$.
  Because $\mathcal{H}$ is the Voronoi cell of $A_2$ (not $\widehat{A}_2$), a Voronoi vertex
  $u_0 = (0, r_\star / \sqrt{3}) \in \mathcal{H}$ satisfies $|u_0 \cdot s| = \frac{2}{3}$ for
  two of the six dual first-shell vectors $s \in S^\star$ and $|u_0 \cdot s| = \frac{1}{3}$ for
  the remaining four. At $u_0$,
  $$\sum_{s \in S^\star} w_s(u_0) = 18 < \frac{64}{3} = 48 r_\star^2 |u_0|^2.$$
- **Formal counterexample**: `Papers.arxiv_2511_03353.wsufirstshell_counterexample` (and exact
  evaluation `Papers.arxiv_2511_03353.sum_firstDualShell_shellCosWeight_hexVoronoiVertex`) in
  `Papers/arxiv-2511.03353/LatticeSumLargeAlpha.lean`.
- **Formalization**: For all $u \in \mathcal{H}$ and $s \in S^\star$, the sharp bound is
  $|u \cdot s| \le \frac{2}{3}$, giving $1 - \cos(2\pi t) \ge \frac{27}{8} t^2$ on
  $[-2/3, 2/3]$ (attained at $t = \pm 2/3$) and hence the sharp lower bound
  $$\sum_{s \in S^\star} w_s(u) \ge \frac{81}{2} r_\star^2 |u|^2$$
  (`Papers.arxiv_2511_03353.sum_firstDualShell_shellCosWeight_ge`). This yields the exact same
  conclusion for Lemma C.1 (`210large`, `psiSum_sub_zero_ge_large_alpha`) and Proposition 2.12
  (`prop:minimality`) with a positive constant.

### 2. Missing Jacobian Factor `u` in `(TwoInteg)`

- **Location**: `localopt_with_CM_all.tex:1332-1336` (`arXiv:2511.03353v1`), Section 3.3, Step 3
  (`TwoInteg`).
- **Note**: Performing the substitution $u = \sqrt{\alpha}\, r$ in
  $\int_1^\infty r e^{-\pi \alpha r^2}\,dr$ produces
  $\alpha^{-1} \int_{\sqrt{\alpha}}^\infty u e^{-\pi u^2}\,du = (2\pi \alpha)^{-1} e^{-\pi \alpha}$,
  whereas equation `(TwoInteg)` omits the factor $u$ and prints
  $$\int_1^\infty r f(r)\,dr = \int_0^\infty \alpha^{-1} \int_{\sqrt{\alpha}}^\infty e^{-\pi u^2}\,du\,dW_f(\alpha).$$
  For the c.m.s.d. potential $f = \Phi_1$ ($W_f = \delta_1$), the left-hand side is
  $\int_1^\infty r e^{-\pi r^2}\,dr$, which is strictly larger than
  $\int_1^\infty e^{-\pi u^2}\,du$.
- **Formal counterexample**: `Papers.arxiv_2511_03353.twoInteg_rhs_counterexample` in
  `Papers/arxiv-2511.03353/GaussianMixture.lean`.
- **Formalization**: The exact Tonelli identity
  $$\int_1^\infty r f(r)\,dr = \int_0^\infty (2\pi \alpha)^{-1} e^{-\pi \alpha}\,dW_f(\alpha)$$
  (with integrand $\infty$ at $\alpha = 0$) is proved in
  `Papers.arxiv_2511_03353.lintegral_mul_cmsd_eq`, yielding the exact integrability
  equivalence of Remark 1.1 (`rem:integrability`) in
  `Papers.arxiv_2511_03353.integrableOn_mul_iff_bernsteinMeasure`.

### 3. Existence of the Finite-Ball Energy Limit in Appendix A

- **Location**: `localopt_with_CM_all.tex:1359-1367` (`arXiv:2511.03353v1`), Appendix A
  (`sec:proof_periodic`, `limLN`).
- **Note**: In the proof of Lemma 2.1 (`lem:Station`), the paper asserts that for any
  bounded perturbation $\mathbf{p}$ of $A_2$, the finite-ball energy average
  $$\frac{1}{|(A_2 + \mathbf{p}) \cap B_r|} \sum_{x, y \in (A_2 + \mathbf{p}) \cap B_r,\, x \neq y} f(|x - y|)$$
  converges as $r \to \infty$ (and equals the limit along parallelograms $\Lambda_N$). For a
  general non-stationary bounded perturbation $\mathbf{p}$ satisfying the standing assumption
  $\|\mathbf{p}\| \le r_\star / 20$, this limit need not exist: alternating $\mathbf{p}$ on
  exponentially growing annuli between the unperturbed lattice $0$ and a strictly higher-energy
  periodic perturbation causes the ball energy average to oscillate permanently between two
  distinct values as $r \to \infty$.
- **Formal counterexample**: `Papers.arxiv_2511_03353.appendixA_lim_exists_counterexample` in
  `Papers/arxiv-2511.03353/PeriodicApproximation.lean`.
- **Formalization**: Lemma 2.1 (`lem:Station`, `Papers.arxiv_2511_03353.exists_periodic_configEnergy_le`)
  is proved directly for the `liminf` energy definition `(def:Ef)` by taking a radius $r$
  realizing the `liminf` within $\delta / 4$, covering $B_r$ by translates of a large periodic
  fundamental parallelogram, and selecting a tile whose internal energy average is at most the
  global ball average (pigeonhole principle) to define the periodic extension $\mathbf{p}_{\mathrm{per}}$.
  This preserves Lemma 2.1 and all downstream theorems without strengthening any hypotheses.

## Source & Attribution

- **Title**: *The hexagonal lattice is universally locally optimal*
- **Author(s)**: Thomas Leblé
- **Copyright**: Copyright © 2025 Thomas Leblé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03353 (`arXiv:2511.03353v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
