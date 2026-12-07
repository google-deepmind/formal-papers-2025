# Brownian Motion on Spaces of Discrete Regular Curves

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karen Habermann and Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves* (`arXiv:2510.24593v1`, DOI: `10.1214/26-ECP768`, *Electronic Communications in Probability*, Vol. 31, 2026, Art. 20, 1–11). All paper-specific declarations reside in `namespace Papers.arxiv_2510_24593` across the modules in `Papers/arxiv_2510_24593/`.

## Formalization Notes

Source: Karen Habermann and Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*, `arXiv:2510.24593v1` (`main.tex`, DOI: `10.1214/26-ECP768`).

### 1. Display Equation `(1)` (`main.tex:245-248`)

- **Location in compiled TeX**: Section 2, inside the proof of Lemma 6, `main.tex:244-248`.
- **Statement in `arXiv:2510.24593v1`**: Quoting Cerqueira–Hartman–Klassen–Bauer [5, Proof of Lemma 4.4], for $m \ge 2$ and a curve $v : [0, T) \to \mathbb{R}_*^{d \times n}$ with $\left.\frac{\mathrm{d}}{\mathrm{d}t} v(t)\right|_{t=0} = h$, display equation `(1)` is printed as
  $$\left|\left.\frac{\mathrm{d}}{\mathrm{d}t} \log |e_i(v(t))|\right|_{t=0}\right| \le \frac{1}{2^{m-1}} g_v^m(h, h).$$
- **Formalization note**: For general initial velocities $h \in T_v \mathbb{R}_*^{d \times n}$, the left-hand side is $1$-homogeneous in $h$ whereas the quadratic form $g_v^m(h, h)$ is $2$-homogeneous, because the square root on the Riemannian norm $\|h\|_{g^m} = \sqrt{g_v^m(h, h)}$ from [5, Proof of Lemma 4.4] was omitted in display `(1)`. Along a homothety curve $\gamma(t) = (1 + \varepsilon t) v_0$ through the regular $n$-gon $v_0 \in \mathbb{R}_*^{d \times n}$ ($d \ge 2$, $n \ge 3$, $m \ge 2$) with $\varepsilon = (g_{v_0}^m(v_0, v_0) + 1)^{-1} > 0$, one has $\left|\left.\frac{\mathrm{d}}{\mathrm{d}t} \log |e_i(\gamma(t))|\right|_{t=0}\right| = \varepsilon > 2^{-(m-1)} \varepsilon^2 g_{v_0}^m(v_0, v_0) = 2^{-(m-1)} g_{v_0}^m(h, h)$; this is verified in `Papers.arxiv_2510_24593.exists_counterexample_unrooted_keyEstimate` (`Papers/arxiv_2510_24593/GeodesicCompleteness.lean`).
- **Resolution and impact on main results**: Replacing $g_v^m(h, h)$ with $\sqrt{g_v^m(h, h)}$ gives the sharp $1$-homogeneous bound
  $$\left|\left.\frac{\mathrm{d}}{\mathrm{d}t} \log |e_i(v(t))|\right|_{t=0}\right| \le \frac{1}{2^{m-1}} \sqrt{g_v^m(h, h)},$$
  proved in `Papers.arxiv_2510_24593.abs_derivWithin_log_edgeLength_le` (`Papers/arxiv_2510_24593/GeodesicCompleteness.lean`). Along unit-speed curves ($g_v^m(h, h) = 1$) both expressions agree, so Lemma 6, Proposition 7, and Theorems 1–3 hold verbatim as stated in `arXiv:2510.24593v1`.

### 2. Grigor'yan's Volume-Growth Criterion (Theorem 2 and Theorem 3, `main.tex:159-172`, `main.tex:309-316`)

- All declarations in this formalization—including Theorem 3 (`grigoryan_stochastic_completeness`), Theorem 2 (`isStochasticallyComplete_regularCurveManifold`), and the completeness witnesses (`regularPolygon_completeness_witness`, `regularPolygon_stochasticCompleteness_witness`)—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), invoking the proved `PaperLib` theorems `ProbabilityTheory.isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume` and `ProbabilityTheory.isStochasticallyComplete_of_grigoryan` in `PaperLib.Probability.Diffusion.GrigoryanCriterion`.

## Source & Attribution

- **Title**: *Brownian motion on spaces of discrete regular curves*
- **Author(s)**: Karen Habermann, Emmanuel Hartman
- **Copyright**: Copyright © 2025 Karen Habermann, Emmanuel Hartman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24593 (`arXiv:2510.24593v1`, formalized version `arXiv:2510.24593v1`); DOI: https://doi.org/10.1214/26-ECP768; Electronic Communications in Probability, Volume 31 (2026), Article Number 20, 1-11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, lemma, proposition, theorem, discretization algorithm, and Section 4 analytical calculation in `main.tex` (`arXiv:2510.24593v1`) is formalized on smooth Riemannian manifold and martingale-problem carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Section 1 smooth manifold and discrete Sobolev Riemannian metric constructions (`DiscreteRegularCurves`, `sobolevMetric`, `SobolevCurveSpace`, path-connectedness for $d \ge 2$ and $n \ge 3$, `RegularCurveManifold`, and regular $n$-gon witnesses);
- Theorem 1: both directions of the geodesic completeness characterization $(\mathbb{R}_*^{d \times n}, g^m)$ is geodesically complete if and only if $m \ge 2$ (for $d \ge 2$, $n \ge 3$);
- Theorem 3 (`main.tex:166-172`, `grigoryan_stochastic_completeness`, citing Grigor'yan 1986/1999) and Theorem 2 (`main.tex:159-161`, `main.tex:309-316`, `isStochasticallyComplete_regularCurveManifold`) establishing stochastic completeness for $m \ge 2$;
- Lemma 4: reduced coprime rational representation of $g_v^m(h, h)$ in the Euclidean edge lengths over `MvPolynomial (Fin n) ℝ` with denominator factors restricted to $|e_i(v)|$, $|e_i(v)| + |e_{i-1}(v)|$, and $\sum_{i=0}^{n-1} |e_i(v)|$;
- Coordinate Riemannian volume density identity $\mathrm{vol}_{g^m} = \sqrt{\det \mathbf{G}^m}\,\mathrm{d}V$ and Lemma 5: Hadamard upper bound on $\det \mathbf{G}^m(v)$ by a reduced edge-rational function;
- Lemma 6: exponential upper and lower bounds on edge lengths and Euclidean diameter bounds on Riemannian geodesic balls $B_{g^m}(v_0, r)$ for $m \ge 2$;
- Proposition 7: geodesic ball volume bound $V_{g^m}(v_0, r) \le (2r)^{dn} D_0 \exp(D_1 r)$ for $m \ge 2$, positive homothety isometries of $g^m$, divergence $V_{g^m}(v_0, r) \to \infty$ as $r \to \infty$, and divergence of Grigor'yan's integral $\int_a^\infty \frac{r\,\mathrm{d}r}{\log V_{g^m}(v_0, r)} = \infty$;
- Section 3 and Algorithm 1: inverse metric matrix $(\mathbf{G}^m)^{-1}$, Cholesky diffusion factor $\sigma(v)\sigma(v)^\top = (\mathbf{G}^m)^{-1}(v)$, coordinate Brownian drift $b^j(v)$ and logarithmic-determinant identities, coordinate expansion of the Riemannian Brownian generator $\frac{1}{2}\Delta^{d \times n, m}$, and the Euler–Maruyama recurrence with one-step mean and covariance consistency;
- Section 4: the normalized planar triangle submanifold $\overline{\mathbb{R}}_*^{2 \times 3} = \mathbb{R}^2 \setminus \{(1, 0), (-1, 0)\}$, conformal pullback metric $f_m(v)\langle \cdot, \cdot \rangle$, explicit formulas for $f_0$, $f_1$, and $f_2$, and exact singularity asymptotics $f_0(v) \to \frac{1}{32}$, $r f_1(v) \to \frac{1}{4}$, $r^2 f_2(v) \to 8$, and $r^m f_m(v) \to C_m > 0$ for all $m \in \mathbb{N}$ as $r = |e_0(v)| \to 0^+$.
- **Empirical figures and heuristic remarks**: Figures 1–3 (`brownian.png`, `metric_orders.png`, `f0.png`, `f1.png`, `f2.png`) are numerical trajectory and contour plots; all mathematical definitions, SDE coefficients, discretization equations, and conformal-factor asymptotics underlying those plots are formalized in `EulerMaruyama.lean` and `Triangles.lean`. Open questions raised by the authors regarding stochastic completeness for $m \in \{0, 1\}$ are discussed in the paper only heuristically and are not stated as theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_24593/Defs.lean` | Ambient space `CurveAmbient d n`, cyclic shifts, `DiscreteRegularCurves d n`, discrete edges and arc-length derivatives `arcLengthDeriv`, `sobolevForm`, smooth Riemannian metric `sobolevMetric d n m`, `SobolevCurveSpace d n m`, global path-connectedness (`2 ≤ d`, `3 ≤ n`), `RegularCurveManifold hd hn m`, and `regularPolygon` witnesses. |
| `Papers/arxiv_2510_24593/GeodesicCompleteness.lean` | Discrete Sobolev–Poincaré inequalities, logarithmic edge-length derivative bound (`abs_derivWithin_log_edgeLength_le`), Lemma 6 (`edgeLength_bounds_on_geodesicBall`), Theorem 1 (`isGeodesicallyComplete_regularCurveManifold_iff`), and statement-discrepancy witness `exists_counterexample_unrooted_keyEstimate`. |
| `Papers/arxiv_2510_24593/EdgeRational.lean` | Edge-denominator submonoid `edgeDenomSubmonoid n` in `MvPolynomial (Fin n) ℝ`, UFD irreducibility and coprime reduction, Lemma 4 (`sobolevForm_self_isEdgeRational`), coordinate metric matrix `sobolevMetricMatrix`, Riemannian volume formula (`riemannianVolume_sobolevCurveSpace_eq_lintegral`), and Lemma 5 (`det_sobolevMetricMatrix_le_edgeRational`). |
| `Papers/arxiv_2510_24593/StochasticCompleteness.lean` | Proposition 7 (`sobolevGeodesicBallVolume_le_pow_mul_exp`, `geodesicBallVolume_regularCurveManifold_le_pow_mul_exp`), Theorem 3 (`grigoryan_stochastic_completeness`), positive homothety invariance (`sobolevForm_smul`), unbounded ball volume (`tendsto_geodesicBallVolume_regularCurveManifold_atTop`), Grigor'yan integral divergence (`tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold`), and Theorem 2 (`isStochasticallyComplete_regularCurveManifold`). |
| `Papers/arxiv_2510_24593/EulerMaruyama.lean` | Inverse metric matrix `sobolevInvMetricMatrix`, Cholesky diffusion factor `sobolevCholeskyDiffusion` ($\sigma\sigma^\top = (\mathbf{G}^m)^{-1}$), coordinate Brownian drift `sobolevBrownianDrift` and log-determinant formulas, coordinate generator identity `halfLaplaceBeltrami_sobolevCurveSpace_eq_drift_add_diffusion`, and Algorithm 1 (`eulerMaruyamaStep`, `eulerMaruyamaFiniteTrajectory`). |
| `Papers/arxiv_2510_24593/Triangles.lean` | Normalized planar triangles `NormalizedTriangles`, smooth embedding `triangleEmbed`, conformal factors `triangleConformalFactor` ($f_m$), pullback conformal identity `pullback_sobolevMetric_triangleEmbed`, closed forms for $f_0, f_1, f_2$, and $r \to 0^+$ singularity asymptotics (`tendsto_triangleConformalFactor_zero`, `tendsto_mul_triangleConformalFactor_one`, `tendsto_sq_mul_triangleConformalFactor_two`, `exists_pos_tendsto_pow_mul_triangleConformalFactor`). |
| `PaperLib/Probability/Diffusion/RiemannianBrownian.lean` | Paper-independent Stroock–Varadhan martingale-problem formulation of exploding and global Riemannian Brownian motion via $\frac{1}{2}\Delta_M$ on `OnePoint M`, explosion time, stochastic completeness, geodesic ball volume, compact/Euclidean base cases, and super-quadratic sharpness under standard Lean axioms. |
| `PaperLib/Probability/Diffusion/GrigoryanCriterion.lean` | Quadratic-exponential criticality theorems under standard Lean axioms, Grigor'yan's volume-growth criterion `ProbabilityTheory.isStochasticallyComplete_of_grigoryan` and `ProbabilityTheory.isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume`, and quadratic-exponential, compact, and Euclidean corollaries. |
