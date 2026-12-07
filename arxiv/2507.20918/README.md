# `arxiv-2507.20918` — Coherent Structures in Flame Fronts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in:

> Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*, `arXiv:2507.20918v1` (`arXiv:2507.20918`, 2025), https://arxiv.org/abs/2507.20918.

## Formalization Notes

Source file: `Traveling_Flames-arxiv.tex` (Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*, `arXiv:2507.20918v1`, 2025).

None of the items below affect the validity of the paper's main existence theorems (Theorems 2–4). Each item documents an intermediate formula or statement discrepancy in the compiled TeX, together with its compiling Lean 4 witness and the amended statement proved in `namespace Papers.arxiv_2507_20918`.

---

### 1. Integrand $\cos(\sigma)$ vs. $\cos(\theta(\sigma))$ Leading to Equation (9) (Section 2, line 227)

- **Compiled location (`Traveling_Flames-arxiv.tex`, line 227)**:
  > `2\pi = x(2\pi) - x(0) = \int_{0}^{2\pi} x_{\sigma}(\sigma)\ \mathrm{d}\sigma = \frac{L}{2\pi}\int_{0}^{2\pi}\cos(\sigma)\ \mathrm{d}\sigma.`
- **Mathematical note**: Since $x_\sigma(\sigma) = \frac{L}{2\pi}\cos(\theta(\sigma))$ (line 223), the integrand on the right-hand side is $\cos(\theta(\sigma))$ (as immediately written in (9) on line 231), whereas $\int_0^{2\pi} \cos(\sigma)\,\mathrm{d}\sigma = 0$ vanishes identically, making $\frac{L}{2\pi}\int_0^{2\pi}\cos(\sigma)\,\mathrm{d}\sigma = 0 \ne 2\pi$ for every $L \in \mathbb{R}$.
- **Lean witness & repair (`WaveKinematics.lean`)**:
  - Discrepancy witness: `Papers.arxiv_2507_20918.intervalIntegral_cos_id_two_pi_eq_zero`.
  - Repaired length formula: `Papers.arxiv_2507_20918.length_eq_four_pi_sq_div` and `Papers.arxiv_2507_20918.arclengthElem_eq_two_pi_div`.

---

### 2. Quadratic Curvature Coefficient $1 + \frac{\alpha}{2}$ vs. $1 + \frac{\alpha^2}{2}$ in Equation (10) and $F$ (Sections 1, 3, and 4)

- **Compiled locations (`Traveling_Flames-arxiv.tex`, lines 81, 272, 276, and 601)**:
  - Equation (2) (line 81) and Equation (16) (line 601) specify the quadratic curvature term in the nonlinear normal-velocity closure as $\left(1 + \frac{\alpha}{2}\right)\kappa^2$.
  - Line 272 (Equation (10)) and line 276 ($F(\theta, \beta; \alpha)$) write $\left(1 + \frac{\alpha^2}{2}\right)\frac{\theta_\sigma^2}{s_\sigma^2}$.
- **Mathematical note**: Substituting $\kappa = \theta_\sigma / s_\sigma$ into (2) gives coefficient $1 + \frac{\alpha}{2}$, which differs from $1 + \frac{\alpha^2}{2}$ by $\frac{\alpha^2 - \alpha}{2}\frac{\theta_\sigma^2}{s_\sigma^2}$. For every nonlinear bifurcation value $\alpha_0 = \mathrm{flameAlpha0}\ k_0 < -3$, $\alpha_0^2 - \alpha_0 > 12 > 0$, so the two operators are distinct on `flameOpenDomain` (though their linearizations at $\theta = 0$ coincide because $\theta_\sigma^2$ is quadratic in $\theta$).
- **Lean witnesses & dual formalization (`CurveReconstruction.lean`, `BifurcationOperators.lean`, `ExistenceTheorems.lean`)**:
  - Pointwise and Banach-space separation witnesses: `Papers.arxiv_2507_20918.nonlinRecastRHS_sub_nonlinNormalVelRHS`, `Papers.arxiv_2507_20918.nonlinRecastRHS_ne_nonlinNormalVelRHS_witness`, and `Papers.arxiv_2507_20918.exists_mem_flameOpenDomain_nonlinRecastModelMap_ne_nonlinModelMap`.
  - Complete proof of Theorem 3 for **both** closures: `Papers.arxiv_2507_20918.first_existence_theorem` (with $1 + \alpha/2$, matching (2) and (16)) and `Papers.arxiv_2507_20918.first_existence_theorem_recast` (with $1 + \alpha^2/2$, matching (10) and line 276).

---

### 3. Open Neighborhood Domain vs. Global Space in Item `(iii)` of the Proof of Theorem 3 (Section 3, line 311)

- **Compiled location (`Traveling_Flames-arxiv.tex`, line 311)**:
  > `(iii) F \in C^2(H^3_{\text{odd}} \times \mathbb{R}\times\mathbb{R}, L^2_{\text{even}}).`
- **Mathematical note**: Theorem 2 (line 244) requires only local $C^2$ regularity $F \in C^2(U \times V, Z)$ on open neighborhoods $U \ni (\theta_0, \beta_0)$ and $V \ni \alpha_0$. On the full space $H^3_{\mathrm{odd}}$, there exist odd profiles (such as $c \sin\sigma$ with $c \in (0, \pi)$ at the first zero of $J_0$) for which $\int_0^{2\pi} \cos(\theta(\sigma))\,\mathrm{d}\sigma = 0$, so no real curve length $L \in \mathbb{R}$ satisfies $L \int_0^{2\pi} \cos(\theta(\sigma))\,\mathrm{d}\sigma = 4\pi^2$ in (9) (even though $s_\sigma^{-1} = (2\pi)^{-1}\int_0^{2\pi}\cos(\theta(\sigma))\,\mathrm{d}\sigma$ itself extends real-analytically across the zero locus). Restricting to the open neighborhood $\mathrm{flameOpenDomain} = \{(\theta, \beta) \in H^3_{\mathrm{odd}} \times \mathbb{R} \mid \int_0^{2\pi} \cos(\theta(\sigma))\,\mathrm{d}\sigma > 0\}$ around $(0, 1)$ keeps $L > 0$ and $s_\sigma > 0$ finite and positive and satisfies hypothesis `(iii)` of Theorem 2 directly.
- **Lean witnesses & repair (`CosineNemytskii.lean`, `BifurcationOperators.lean`)**:
  - Vanishing-denominator witnesses on `H3Odd`: `Papers.arxiv_2507_20918.exists_sinMode_meanCos_eq_zero`, `Papers.arxiv_2507_20918.exists_h3Odd_integral_cos_eq_zero`, and `Papers.arxiv_2507_20918.exists_h3Odd_not_exists_length_mul_integral_cos`.
  - Open-domain $C^\infty$ regularity and smooth polynomial-in-`meanCos` extension: `Papers.arxiv_2507_20918.isOpen_flameOpenDomain`, `Papers.arxiv_2507_20918.contDiffOn_nonlinShiftedOp`, `Papers.arxiv_2507_20918.contDiffOn_nonlinRecastShiftedOp`, and `Papers.arxiv_2507_20918.contDiffOn_linShiftedOp`.

---

### 4. Cubic Discriminant Simplification in the Proof of Theorem 3 (Section 3, lines 358–360)

- **Compiled location (`Traveling_Flames-arxiv.tex`, lines 349–360)**:
  > `\Delta = 18abcd - 4 b^3 d + b^2 c^2 - 4ac^3 - 27 a^2 d^2` ... `a = -k_0^2, b = -3k_0^2, c = 1, d = -1, so that upon simplifying we obtain \Delta = -72k_0^4 - 108k_0^3 + 4k_0^2 = 4k_0^2(-18k_0^2 - 27k_0 + 1).`
- **Mathematical note**: Substituting $a = -k_0^2$, $b = -3k_0^2$, $c = 1$, $d = -1$ gives $-4 b^3 d = -108 k_0^6$ (rather than $-108 k_0^3$) and $18abcd + b^2 c^2 - 27 a^2 d^2 = -72 k_0^4$, yielding the exact discriminant
  $$\Delta = -108 k_0^6 - 72 k_0^4 + 4 k_0^2 = 4 k_0^2 (-27 k_0^4 - 18 k_0^2 + 1).$$
  The two expressions agree at $k_0 = 1$ ($-176$) and differ for every $k_0 \ge 2$ (for instance $-8048 \ne -2000$ at $k_0 = 2$), while remaining strictly negative for all $k_0 \ge 1$.
- **Lean witness & repair (`DispersionPolynomial.lean`)**:
  - Discrepancy witness at $k_0 = 2$: `Papers.arxiv_2507_20918.cubicDiscriminant_paper_typo_ne`.
  - Exact discriminant formula and strict negativity for all $k_0 \ge 1$: `Papers.arxiv_2507_20918.cubicDiscriminant_flameCubicPoly` and `Papers.arxiv_2507_20918.cubicDiscriminant_flameCubicPoly_neg`.

---

### 5. Sylvester Determinant Prefactor in the Proof of Theorem 3 (Section 3, lines 409–419)

- **Compiled location (`Traveling_Flames-arxiv.tex`, lines 409–419)**:
  > `\text{res}(p,q) = \det(...) = 4k_0^2(27k_0^4 + 18k_0^2 - 1).`
- **Mathematical note**: Evaluating the displayed $5 \times 5$ Sylvester determinant gives prefactor $4 k_0^4$ rather than $4 k_0^2$:
  $$\det S(q, p) = 4 k_0^4 (27 k_0^4 + 18 k_0^2 - 1).$$
  Both expressions agree at $k_0 = 1$ ($176$) and differ for all $k_0 \ge 2$ (for instance $32192 \ne 8048$ at $k_0 = 2$), and both are strictly positive for every $k_0 \ge 1$, preserving $p(\alpha_0) \ne 0$.
- **Lean witness & repair (`DispersionPolynomial.lean`)**:
  - Discrepancy witness at $k_0 = 2$: `Papers.arxiv_2507_20918.det_flameSylvesterMatrix_paper_typo_ne`.
  - Exact determinant, resultant identification, and strict positivity for all $k_0 \ge 1$: `Papers.arxiv_2507_20918.det_flameSylvesterMatrix`, `Papers.arxiv_2507_20918.det_flameSylvesterMatrix_eq_resultant`, `Papers.arxiv_2507_20918.det_flameSylvesterMatrix_pos`, and `Papers.arxiv_2507_20918.flameTransversalPoly_eval_flameAlpha0_ne_zero`.

---

### 6. Radicand Signs in the Leading-Order Nonlinear Mode Display and $k_0 = 3$ Threshold Label (Section 4, lines 565 and 606)

- **Compiled locations (`Traveling_Flames-arxiv.tex`, lines 565 and 606)**:
  - Line 565 writes *"For $\alpha_0 = 35$ there are two superharmonically unstable eigenfunctions (with wavenumbers $k = 1$ and $k = 2$)"*, whereas for $k_0 = 3$ the bifurcation threshold is $\alpha_0 = 4 k_0^2 + 1 = 37$ (as in Figure 3, line 499). Both $\alpha_0 = 37$ and $\alpha_0 = 35$ yield the exact same unstable positive integer wavenumber set $\{1, 2\}$ (`Papers.arxiv_2507_20918.unstablePosNatModes_thirtySeven` and `Papers.arxiv_2507_20918.unstablePosNatModes_thirtyFive`).
  - Line 606 writes the leading-order periodic solution of $(\alpha_0 - 1)\theta_{1,\sigma} + \alpha_0^2(\alpha_0 + 3)\theta_{1,\sigma\sigma\sigma} = 0$ with frequency $\frac{\sqrt{\alpha_0 - 1}}{|\alpha_0|\sqrt{\alpha_0 + 3}}$. Since every real root $\alpha_0 = \mathrm{flameAlpha0}\ k_0$ ($k_0 \ge 1$) satisfies $\alpha_0 < -3$, both $\alpha_0 - 1 < 0$ and $\alpha_0 + 3 < 0$ have no real square roots individually, whereas their ratio $\frac{\alpha_0 - 1}{\alpha_0^2(\alpha_0 + 3)} = \frac{1 - \alpha_0}{\alpha_0^2(-(\alpha_0 + 3))} > 0$ is positive with real frequency $\frac{\sqrt{1 - \alpha_0}}{|\alpha_0|\sqrt{-(\alpha_0 + 3)}} = k_0$.
- **Lean witness & repair (`StabilityDispersion.lean`)**:
  - Radicand sign witness: `Papers.arxiv_2507_20918.flameAlpha0_radicand_signs`.
  - Repaired real frequency and ODE verification: `Papers.arxiv_2507_20918.nonlinLeadingFreq`, `Papers.arxiv_2507_20918.nonlinLeadingMode_solves_ode`, and `Papers.arxiv_2507_20918.nonlinLeadingFreq_flameAlpha0`.

## Source & Attribution

- **Title**: *Coherent Structures in Flame Fronts*
- **Author(s)**: Sultan Aitzhan, Benjamin F. Akers, David M. Ambrose
- **Copyright**: Copyright © 2025 Sultan Aitzhan, Benjamin F. Akers, David M. Ambrose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20918 (`arXiv:2507.20918`, `arXiv:2507.20918v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & Shared Foundations**: All paper declarations reside in `namespace Papers.arxiv_2507_20918`, built on top of periodic Sobolev spaces `TauCeti.CircleSobolev`, real/even/odd periodic Sobolev subspaces in `PaperLib.Analysis.Sobolev.CircleParity`, and the Banach-space Crandall–Rabinowitz bifurcation and Taylor-jet theory in `PaperLib.Analysis.Bifurcation.{SimpleEigenvalue,CrandallRabinowitz,BifurcationDirection}`.
- **Analytical vs. Numerical Scope**: Every definition, geometric identity, operator recasting, polynomial/resultant proof, Fredholm index calculation, Crandall–Rabinowitz existence theorem (Theorems 2–4, together with elliptic regularity bootstrap to classical $C^3$ $2\pi$-periodic traveling flame-front curves), and analytical perturbation and linear-stability derivation in Sections 1–4 is formalized. The pseudo-spectral quasi-Newton continuation curves and IMEX evolutionary simulation plots in Figures 1–8 of Section 4 are numerical experiments rather than mathematical theorems and lie outside formal theorem scope.
- **Source Statement Notes**: Minor algebraic/typographical discrepancies in intermediate formulas of `arXiv:2507.20918v1` (none affecting the paper's existence conclusions; for the quadratic curvature coefficient $1 + \alpha/2$ in `(2)`/`(16)` versus $1 + \alpha^2/2$ in `(10)` and $F$, Theorem 3 is proved for both variants) are documented with compiling witnesses in `## Formalization Notes`.

## Module Architecture

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| `Papers/arxiv_2507_20918.lean` | 90 | Top-level re-export umbrella for `Papers.arxiv_2507_20918`. |
| `WaveKinematics.lean` | 521 | Planar orthonormal frame `(unitTangent, unitNormal)`, horizontal and vertical traveling velocity decompositions (`(3)`–`(4)`, `(6)`–`(7)`), arclength evolution $s_{\sigma t} = V_\sigma - \theta_\sigma U$, tangential velocity compatibility, and period length formula `(9)`. |
| `CurveReconstruction.lean` | 521 | Normalized arclength element `curveArclengthElem`, period length `curveLength`, reconstructed curve `(reconstructX, reconstructY)`, horizontal quasi-periodicity `(8)`, coordinate-free PDE recastings (`(1)`, `(2)`, `(10)`, `(13)`, `(16)`), and flat-state benchmark. |
| `FourierModes.lean` | 600 | Periodic Banach spaces `H3Odd`, `H2Even`, `L2Even` on `AddCircle.realOddSobolev` / `AddCircle.realEvenSobolev`, derivative and bilinear product operators, Fourier modes `sinMode` / `cosMode`, biorthogonality, completeness, and weighted synthesis. |
| `CosineNemytskii.lean` | 497 | Smooth cosine Nemytskii operator `cosH3Odd`, mean-cosine functional `meanCos`, classical $C^2$ periodic evaluation maps `evalReal` / `evalRealDeriv` / `evalRealDeriv2`, integral identity $(2\pi)^{-1}\int_0^{2\pi}\cos(\theta(\sigma))\,d\sigma$, and sign-change witness on `H3Odd`. |
| `DispersionPolynomial.lean` | 745 | Cubic dispersion polynomial `flameCubicPoly` (`(11)`), cubic discriminant $\Delta < 0$, unique simple real root `flameAlpha0 k₀ ∈ (-4, -3)`, $5 \times 5$ Sylvester matrix and resultant positivity, transversality $p(\alpha_0) \ne 0$, and root localizations for $k_0 = 1, 2, 3$. |
| `LinearizedOperator.lean` | 398 | Linearized operator `flameLinearOp` on $H^3_{\mathrm{odd}} \times \mathbb{R} \to L^2_{\mathrm{even}}$, 1D kernel `span {(sinMode k₀, 0)}`, closed codimension-1 range `ker (cosCoeffEven k₀)`, Fredholmness and index $0$, and closed complement `flameDomCompl`. |
| `BifurcationOperators.lean` | 745 | Open positivity domain `flameOpenDomain` (`0 < meanCos θ`), nonlinear and linear operators `nonlinModelMap`, `nonlinRecastModelMap`, `linModelMap`, $C^\infty$ regularity on $\mathbb{R} \times \mathrm{flameOpenDomain}$, Fréchet linearizations, and `IsCrandallRabinowitzAt`. |
| `SimpleEigenvalueBifurcation.lean` | 385 | Theorem 2 (Kielhöfer Theorem I.5.1): state-first Crandall–Rabinowitz bifurcation from a simple eigenvalue (`crandall_rabinowitz_bifurcation`) on arbitrary real Banach spaces $X \times \mathbb{R} \to Z$. |
| `SecondDerivative.lean` | 339 | Exact second Fréchet derivatives of `cosH3Odd` and `linShiftedOp` at the trivial flat state (`fderiv_fderiv_linShiftedOp_zero_sinMode_one`). |
| `EllipticBootstrap.lean` | 681 | Elliptic regularity bootstrap lifting any $H^3_{\mathrm{odd}} \times \mathbb{R}$ traveling-wave solution to `CircleSobolev 5 ℂ` and a classical $C^3$ $2\pi$-periodic curve satisfying `(1)`, `(2)`, `(6)`–`(10)`, `(13)`, and `(16)` pointwise (`linModel_classical_traveling_curve`, `nonlinModel_classical_traveling_curve`, `nonlinRecastModel_classical_traveling_curve`). |
| `ExistenceTheorems.lean` | 663 | Theorem 3 (`first_existence_theorem`, `first_existence_theorem_recast`) and Theorem 4 (`second_existence_theorem`): smooth bifurcating curves, mode-amplitude injectivity, infinite solution families in every neighborhood of $(0, 1, \alpha_0)$, and classical $C^3$ curve realizations. |
| `StokesPerturbation.lean` | 614 | Section 4 Stokes / Lyapunov–Schmidt perturbation theory: unique $O(\epsilon^2)$ solution $(\theta_2, \beta_2, \alpha_1) = (-\tfrac{1}{96}\sin(2\sigma), \tfrac{1}{4}, 0)$, rigorous Crandall–Rabinowitz second-order Taylor jet at $\alpha_0 = 5$, $O(\epsilon^n)$ Fredholm solvability (`(15)`), and nonlinear leading-order $H^3_{\mathrm{odd}}$ dispersion. |
| `StabilityDispersion.lean` | 548 | Section 4 flat-state linear dispersion $\lambda(k) = -4k^4 + (\alpha - 1)k^2$, complex exponential mode equivalence, unstable band $0 < \lvert k\rvert < \tfrac{1}{2}\sqrt{\alpha - 1}$, superharmonic/subharmonic mode counts at $\alpha_0 = 5, 17, 35, 37$, and nonlinear leading-order frequency analysis. |

*(Companion reusable periodic Sobolev parity module added in `PaperLib/Analysis/Sobolev/CircleParity.lean`, 797 lines, paired 1-to-1 with its mathematical exposition.)*

## Source Correspondence Summary

| Source item (`Traveling_Flames-arxiv.tex`) | Lean declaration(s) (`Papers.arxiv_2507_20918.*`) |
|:--- |:--- |
| Section 1, Equations (1)–(4) | `linNormalVelRHS`, `nonlinNormalVelRHS`, `horizontallyTraveling_velocity_iff` |
| Section 2, Equations (6)–(9), $s_{\sigma t} = V_\sigma - \theta_\sigma U$ | `verticallyTraveling_velocity_iff`, `hasDerivAt_arclength_time`, `tangentialVelocity_deriv_eq_of_arclength_time_eq_zero`, `hasDerivAt_travelingTangentialVelocity`, `length_eq_four_pi_sq_div`, `reconstructX_add_two_pi`, `reconstructY_add_two_pi_of_odd` |
| Section 3, Theorem 2 (lines 239–252) | `crandall_rabinowitz_bifurcation`, `crandall_rabinowitz_bifurcation_smooth` |
| Section 3, Equations (10)–(11), discriminant & Sylvester resultant (lines 270–426) | `nonlinRecastRHS`, `flameCubicPoly`, `cubicDiscriminant_flameCubicPoly_neg`, `existsUnique_root_flameCubicEval`, `rootMultiplicity_flameAlpha0_flameCubicPoly`, `det_flameSylvesterMatrix_pos`, `flameTransversalPoly_eval_flameAlpha0_ne_zero` |
| Section 3, Theorem 3 (lines 288–303) | `first_existence_theorem`, `first_existence_theorem_recast`, `nonlinBranch_classical_traveling_curve`, `nonlinRecastBranch_classical_traveling_curve` |
| Section 3, Theorem 4 (lines 438–448) | `second_existence_theorem`, `linBranch_classical_traveling_curve` |
| Section 4, Equations (13)–(15), $O(\epsilon^2)$ (lines 502–538) | `linNormalVelRHS_eq_standingLinModel`, `existsUnique_stokes_second_order_linear`, `stokes_taylor_jet_linStokesBranch`, `existsUnique_onCorrection_linear`, `existsUnique_onCorrection_linear_five` |
| Section 4, linear flat-state dispersion & superharmonic/subharmonic stability (lines 563–570) | `flatLinearGrowthRate`, `flatExpMode_solves_linearizedEvolution_iff`, `flatLinearGrowthRate_pos_iff`, `unstableIntModes_five`, `flatLinearGrowthRate_five_half_pos`, `unstablePosNatModes_seventeen`, `unstablePosNatModes_thirtySeven`, `unstablePosNatModes_thirtyFive` |
| Section 4, Equation (16), nonlinear leading-order dispersion & root localizations (lines 584–609) | `nonlinNormalVelRHS_eq_standingNonLinModel`, `nonlinLeadingFreq`, `nonlinLeadingMode_solves_ode`, `exists_ne_zero_h3Odd_nonlinLeading_iff`, `flameAlpha0_one_mem_Ioo`, `flameAlpha0_two_mem_Ioo`, `flameAlpha0_three_mem_Ioo` |
