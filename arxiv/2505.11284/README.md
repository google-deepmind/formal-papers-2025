# Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain (`arxiv-2505.11284`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Nicola Paddeu and Alessandro Socionovo, *Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain*, `arXiv:2505.11284v1` (DOI: `10.1137/25m1793997`), compiled from `main.tex`.

None of the main theorems of the paper (Theorems 1.1 and 1.2, Proposition 2.4, Corollary 2.5, and Example 1.3) fail; the items below record localized statement and proof-step discrepancies found during formalization together with compiling counterexamples on the paper's model manifold and the repaired formal statements.

### 1. Normal Hamiltonian Smoothness (Equation (2.10), `main.tex:274–278`)

- **Compiled statement**: Theorem 2.2 (`main.tex:274–278`) defines the normal Hamiltonian $H \in C^\infty(T^*M)$ as the unsquared support function
  $$H_0(\xi) := \max\{\langle \xi, X\rangle \mid X \in \Gamma(\mathcal{D}),\; g(X, X) = 1\},$$
  whereas the normal-extremal proof in Proposition 2.4 (`main.tex:336`) uses the smooth quadratic kinetic Hamiltonian
  $$H(\xi) = \frac{1}{2}\bigl(\langle \xi, V\rangle^2 + \langle \xi, W\rangle^2\bigr) = \frac{1}{2}\max\{\langle \xi, X\rangle^2 \mid X \in \Gamma(\mathcal{D}),\; g(X, X) = 1\}$$
  for a $g$-orthonormal horizontal frame $(V, W)$.
- **Note**: On any sub-Riemannian manifold $(M, \mathcal{D}, g)$, $H_0(\xi) = \sqrt{2 H(\xi)}$ fails to be differentiable along the characteristic locus $\{\xi|_{\mathcal{D}_x} = 0\}$. Along the ray $s \mapsto s\,\mathrm{d}x_1$ over $(0, 0, 0) \in M$ on the model manifold `(modelBaseOpens, modelPsi b, modelMetric a α)`, $H_0$ restricts to $s \mapsto |s|$.
- **Counterexample**: `Papers.arxiv_2505_11284.not_mdifferentiableAt_unsquaredNormalHamiltonian` in `Papers/arxiv_2505_11284/CotangentBridge.lean` proves that `unsquaredNormalHamiltonian` is not manifold-differentiable at the zero covector over `(0, 0, 0)` for every `a b : ℕ` and admissible `α`.
- **Formalization resolution**: Both Hamiltonians are formalized in `Papers/arxiv_2505_11284/HamiltonianExtremal.lean`:
  - `Papers.arxiv_2505_11284.normalKineticHamiltonian` is proved $C^\infty$ on all of $T^*M$ (`contMDiff_normalKineticHamiltonian`), shown equal to $\frac{1}{2}\sup_{\|v\|_g=1} \langle \xi, v\rangle^2$ (`normalKineticHamiltonian_eq_half_sSup_sq`), and used to define `IsNormalCurveOn`.
  - `Papers.arxiv_2505_11284.unsquaredNormalHamiltonian` is linked unconditionally by `unsquaredNormalHamiltonian_eq_sqrt` ($H_0(\xi) = \sqrt{2 H(\xi)}$).

### 2. Christoffel Symbol Formula in Proof of Corollary 2.5 (`main.tex:386–389`)

- **Compiled statement**: In the proof of Corollary 2.5 (`main.tex:386–389`), the projected Levi-Civita Christoffel symbols of $\bar{g} = \mathrm{d}x_1^2 + (1 - \alpha(x_2) x_1 x_2^a)\,\mathrm{d}x_2^2$ along $(0, t)$ are printed as $\Gamma_{22}^1(0, t) = 0$ and $\Gamma_{22}^1(0, t) = \frac{1}{2}\frac{\partial g_{22}}{\partial x_1}(0, t) = -\alpha(t) t^a$.
- **Note**: For the diagonal metric $\bar{g}$, the vanishing component is the second component $\Gamma_{22}^2(0, t) = 0$, while the first component is
  $$\Gamma_{22}^1(0, t) = -\frac{1}{2}\bar{g}^{11}(0, t)\,\frac{\partial \bar{g}_{22}}{\partial x_1}(0, t) = \frac{1}{2}\alpha(t) t^a,$$
  which differs in both sign and factor of $2$ from $-\alpha(t) t^a$.
- **Counterexample**: `Papers.arxiv_2505_11284.christoffelSecondKind_ne_neg_alpha_mul_pow` in `Papers/arxiv_2505_11284/ModelExtremals.lean` proves that for every `a : ℕ` and $\alpha \equiv 1$ at $(0, 1/2)$, $\Gamma_{22}^1(0, 1/2) \ne -(1/2)^a$.
- **Formalization resolution**: `Papers.arxiv_2505_11284.christoffelSecondKind_projectedBilinField_modelMetric` proves $\Gamma((0, 1), (0, 1)) = (\frac{1}{2}\alpha(t) t^a, 0)$ for all $t \in (-1, 1)$, yielding the unchanged Corollary 2.5 equivalence `isNormalCurveOn_modelGamma_Icc_iff`.

### 3. Two-Sided Linear Square-Root Bound (Proof of Theorem 1.1, `main.tex:474–478`)

- **Compiled statement**: At the start of the proof of Theorem 1.1 (`main.tex:474–478`), the text chooses $\varepsilon_1 > 0$ such that
  $$1 - \frac{1}{3} t \le \sqrt{1 - t} \le 1 - \frac{t}{2} \quad \text{for all } t \in (-\varepsilon_1, \varepsilon_1).$$
- **Note**: For every $\varepsilon_1 > 0$ and $t = \min(\varepsilon_1 / 2, 1 / 2) > 0$, we have $\sqrt{1 - t} \le 1 - \frac{t}{2} < 1 - \frac{1}{3} t$, so no such $\varepsilon_1 > 0$ exists on a symmetric interval around $0$.
- **Counterexample**: `Papers.arxiv_2505_11284.not_exists_eps_one_sub_div_three_le_sqrt` in `Papers/arxiv_2505_11284/MinimalityEstimates.lean` refutes the existence of such $\varepsilon_1 > 0$.
- **Formalization resolution**: `Papers.arxiv_2505_11284.abs_deriv_snd_mul_sqrt_modelPhi_sub_one_le` bypasses the two-sided linear bound using the exact algebraic identity $(\sqrt{\phi} - 1)(\sqrt{\phi} + 1) = -\alpha(x_2) x_1 x_2^a$ together with $\frac{1}{2} < \phi < \frac{3}{2}$, proving the weighted upper bound (`integral_modelPsi_mul_horizSpeed_le`) and Theorem 1.1 (`exists_eps_isSubRiemannianGeodesicOn_modelGamma`) directly.

### 4. Quantifier Order on $\xi > 0$ in Lemma 4.1 (`main.tex:694–701, 735`)

- **Compiled statement**: Lemma 4.1 (`main.tex:696`) states that there exist $C, \xi > 0$ (independent of $\varepsilon$) such that for every $\varepsilon > 0$ and every $\rho, h \in (0, \min\{\xi, \varepsilon\})$, there exists a unique $\delta > 0$ making $\omega$ a competing curve for $\gamma_\varepsilon$ with $\delta^3 \le \frac{C}{\varepsilon^{b+1}} h^2 \rho^{b+1}$. In the proof (`main.tex:735`), $\xi$ is in fact chosen depending on $\varepsilon$.
- **Note**: While the statement with $\varepsilon$-independent $\xi > 0$ holds in ambient $\mathbb{R}^3$, an $M$-valued competing curve must remain inside $M = (-\frac{1}{2}, \frac{1}{2}) \times (-1, 1) \times \mathbb{R}$, requiring $\varepsilon(1 + \delta) < 1$ at the top edge of the correction rectangle $E_\delta$. If $\xi > 0$ does not depend on $\varepsilon$, fixing $h = \rho = \frac{1}{2}\min(\xi, \frac{1}{2})$ bounds $\delta$ uniformly away from $0$, forcing $\varepsilon(1 + \delta) \ge 1$ as $\varepsilon \to 1^-$.
- **Counterexample**: `Papers.arxiv_2505_11284.not_exists_uniform_xi_competingCurve_modelManifoldOpens` in `Papers/arxiv_2505_11284/CutCorrection.lean` proves that no $\varepsilon$-independent $C, \xi > 0$ keep the correction curve inside `modelManifoldOpens` for all $\varepsilon \in (0, 1)$ and $\rho, h \in (0, \min\{\xi, \varepsilon\})$.
- **Formalization resolution**: Both forms are proved in `Papers/arxiv_2505_11284/CutCorrection.lean`:
  - `existsUnique_correction_delta_ambient` proves the uniform statement in ambient $\mathbb{R}^3$.
  - `existsUnique_correction_delta_modelManifoldOpens` proves the sharp $M$-valued repair with $C > 0$ independent of $\varepsilon$ and $\xi = \xi(\varepsilon) > 0$, matching `main.tex:735` and feeding directly into Theorem 1.2 (`not_isLocallySubRiemannianGeodesicOn_modelGamma`).

### 5. Convention Notes for $a = 0$ and $b = 0$ ($\mathbb{N}$ Including Zero)

Several expressions in the paper's derivations (such as $(2 + b)^{-2/b}$ at `main.tex:482`, $\omega_2^{b/2 - 1}$ at `main.tex:583`, and the lower bound $(2 - t) t^a \ge \frac{3}{4}$ on $[1, \frac{3}{2}]$ at `main.tex:772`) follow the convention $\mathbb{N} = \{1, 2, \dots\}$. Because Lean's `ℕ` includes `0`, the formalization quantifies over all `a, b : ℕ` where valid and documents the two boundary cases at `0`:

- **Interior degeneracy at $b = 0$ (`main.tex:89–93`)**: For $b \ge 1$, `[X_i, [X_1, X_2]](γ(0)) = 0` (`lieBracket_modelFrame_iterated_modelGamma_zero_of_pos`, `not_isNonDegenerateAbnormalLiftAt_modelGamma_zero` in `ModelExtremals.lean`). At $b = 0$ (the classical Martinet distribution $\psi_0(x) = x_1^2$), `[X_1, [X_1, X_2]](γ(0)) = (0, 0, 2) ≠ 0` (`isNonDegenerateAbnormalAt_modelGamma_zero_of_eq_zero`, `isNonDegenerateAbnormalLiftAt_modelGamma_zero_of_eq_zero`).
- **Cut-length integrand bound at $a = 0$ (`main.tex:772`)**: For $a \ge 1$, $(2 - t) t^a \ge \frac{3}{4}$ on $[1, \frac{3}{2}]$; at $a = 0$, $2 - t < \frac{3}{4}$ on $(\frac{5}{4}, \frac{3}{2}]$ (`not_cut_integrand_le_three_fourths_at_zero` in `NonMinimality.lean`). Using $(2 - t) t^a \ge \frac{1}{2}$ on $[1, \frac{3}{2}]$ together with the signed inequality $\sqrt{1 + x} \le 1 + \frac{x}{2}$ for $x \ge -1$ (replacing $\sqrt{1 + |x|} \le 1 + \frac{|x|}{2}$ at `main.tex:778`) proves Theorem 1.2 for all `a, b : ℕ` with $b > 4a + 4$, including $a = 0$.
- **Bracket-generating mixed partial condition (Eq. (2.1), `main.tex:198–202, 214`)**: Eq. (2.1) writes $\exists n, m \in \mathbb{N}$ with $\frac{\partial^m}{\partial x_2^m}\frac{\partial^n}{\partial x_1^n}\psi(x) \neq 0$ and notes (`main.tex:214`) that this is the Hörmander (bracket-generating) condition. Because $[X_1, X_2] = (\partial\psi/\partial x_1)\,\partial_{x_3}$, iterated Lie brackets require $n \ge 1$ with $m \ge 0$ (excluding non-bracket-generating constants such as $\psi \equiv 1$, while covering Heisenberg $\psi(x) = x_1$ and classical Martinet $\psi_0(x) = x_1^2$). Accordingly, `SatisfiesMixedPartialConditionOn` in `Papers/arxiv_2505_11284/Defs.lean` quantifies over `n m : ℕ` with `1 ≤ n`, and `witnesses_verticalInvariant_and_mixedPartial` in `Papers/arxiv_2505_11284/Model.lean` witnesses $\psi(x) = x_1$ positively and $\psi \equiv 1$ negatively.
- **Minor typographical notes**: Remark 2.1 (`main.tex:264`) prints `\vec{H}` for `\tilde{H}` (formalized with `H` and `Htilde` in `solvesHamiltonEquationsOn_iff_of_mfderiv_eq`). In Lemma 4.1 (`main.tex:730`), $\lim_{\delta \to 0} \frac{(1+\delta)^{b+1}-1}{\delta} = b + 1$ (printed as $1$); using Bernoulli's inequality $(b + 1)\delta^3 \le \delta^2((1+\delta)^{b+1} - 1)$ directly gives the bound with $C = C_1$.

## Source & Attribution

- **Title**: *Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain*
- **Author(s)**: Nicola Paddeu, Alessandro Socionovo
- **Copyright**: Copyright © 2025 Nicola Paddeu, Alessandro Socionovo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11284v1 (`arXiv:2505.11284v1`); DOI: https://doi.org/10.1137/25m1793997; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of `arXiv:2505.11284v1` (`main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

The paper studies rank-$2$ sub-Riemannian structures on open cylinders $M = \Omega \times \mathbb{R} \subset \mathbb{R}^3$ equipped with horizontal frames $X_1 = \partial_{x_1}$, $X_2 = \partial_{x_2} + \psi(x)\,\partial_{x_3}$, and vertically invariant horizontal Riemannian metrics $g$, focusing on the model family

$$M = \left(-\frac{1}{2}, \frac{1}{2}\right) \times (-1, 1) \times \mathbb{R}, \qquad \psi_b(x) = x_1^2 x_2^b, \qquad g_{a,\alpha} = \mathrm{d}x_1^2 + \bigl(1 - \alpha(x_2) x_1 x_2^a\bigr)\,\mathrm{d}x_2^2$$

along the abnormal line $\gamma(t) = (0, t, 0)$. For $b \ge 1$, both length-three iterated Lie brackets $[X_1, [X_1, X_2]]$ and $[X_2, [X_1, X_2]]$ vanish at the interior point $\gamma(0) = (0, 0, 0)$, so $\gamma$ violates the standard Goh/Liu–Sussmann non-degeneracy assumption in the interior of its domain.

Every compiled result in `main.tex` is formalized inside `namespace Papers.arxiv_2505_11284`:

| Paper Item (`main.tex`) | Primary Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`main.tex:104–108`) | `exists_eps_isSubRiemannianGeodesicOn_modelGamma` | `Minimality.lean` |
| Theorem 1.2 (`main.tex:122–125`) | `not_isLocallySubRiemannianGeodesicOn_modelGamma`, `exists_shorter_competingCurve_modelGamma` | `NonMinimality.lean` |
| Example 1.3 (`main.tex:133–137`) | `example_b_eq_ten_strictlyAbnormal_and_nonMinimality`, `exists_metric_change_destroying_strictlyAbnormal_geodesic` | `MainResults.lean` |
| Remark 2.1 (`main.tex:262–265`) | `solvesHamiltonEquationsOn_iff_of_mfderiv_eq` | `CotangentBridge.lean` |
| Theorem 2.2 (Pontryagin Maximum Principle, `main.tex:270–286`) | `pontryagin_maximum_principle_normal_or_abnormal`, `IsSubRiemannianGeodesicOn.isNormalCurveOn_or_isAbnormalCurveOn` | `Pontryagin.lean` |
| Remark 2.3 (`main.tex:296–308`) | `martinetThreeForm_annihilatorOneForm_eq`, `mem_martinetSurface_iff_partialX1_eq_zero`, `isAbnormalCurveOn_iff_partialX1_eq_zero` | `MartinetSurface.lean` |
| Proposition 2.4 (`main.tex:322–355`) | `isNormalCurveOn_iff_isProjectedRiemannianGeodesicOn` | `ProjectedGeodesic.lean` |
| Corollary 2.5 (`main.tex:367–391`) | `isNormalCurveOn_modelGamma_Icc_iff`, `isStrictlyAbnormalCurveOn_modelGamma_Icc_iff` | `ModelExtremals.lean` |
| Lemma 4.1 (`main.tex:694–748`) | `existsUnique_correction_delta_ambient`, `existsUnique_correction_delta_modelManifoldOpens` | `CutCorrection.lean` |

## Module Map

- `Papers/arxiv_2505_11284/Defs.lean`: Cylinder submanifolds `cylinderOpens Ω`, directional partials, rank-$2$ horizontal frames `horizFrame`, annihilating $1$-forms `annihilatorOneForm` / `IsAnnihilatingOneForm`, Martinet surfaces `martinetSurface`, and horizontal / $L^2$-controlled / competing curves.
- `Papers/arxiv_2505_11284/MetricHamiltonian.lean`: Smooth vertically invariant horizontal metrics, projected planar Riemannian metric `projectedRiemannianMetric` (as a `ContMDiffRiemannianMetric`), Carnot–Carathéodory length `subRiemannianLengthOn`, extended distance `subRiemannianEDist`, length-minimizers, and geodesics.
- `Papers/arxiv_2505_11284/HamiltonianExtremal.lean`: Cotangent Hamilton's equations on `TauCeti.CotangentBundle`, smooth quadratic kinetic Hamiltonian `normalKineticHamiltonian` (proved $C^\infty$ and equal to $\frac{1}{2}\sup_{\|v\|_g=1} \langle\xi,v\rangle^2$), unsquared support Hamiltonian `unsquaredNormalHamiltonian`, normal/abnormal/strictly abnormal curves, and length-three Lie-bracket non-degeneracy.
- `Papers/arxiv_2505_11284/Model.lean`: Concrete model `(modelBaseOpens, modelPsi b, modelMetric a α, modelGamma)` and positive/negative witnesses.
- `Papers/arxiv_2505_11284/CotangentBridge.lean`: Ambient cotangent coordinate equivalence, Remark 2.1 (`solvesHamiltonEquationsOn_iff_of_mfderiv_eq`), and the non-differentiability counterexample for `unsquaredNormalHamiltonian`.
- `Papers/arxiv_2505_11284/MartinetSurface.lean`: Uniform coercivity on compacts, triangle inequality and positive definiteness of `subRiemannianEDist`, geodesic–minimizer equivalence, and Remark 2.3 (invariance of `martinetSurface ζ` across arbitrary annihilating $1$-forms).
- `Papers/arxiv_2505_11284/PontryaginControl.lean`: Smooth compactly supported cutoff and globally regular augmented control system on `EuclideanSpace ℝ (Fin 4)`, normal Hamiltonian vector field formula, constant/zero-speed normality, and energy lower bounds for feasible trajectories.
- `Papers/arxiv_2505_11284/Pontryagin.lean`: Proof of Theorem 2.2 (Pontryagin Maximum Principle) under standard Lean axioms via `Dynamics.pontryagin_maximum_principle_fixedHorizon`, deriving either a normal cotangent lift or support inside `martinetSurface ζ`.
- `Papers/arxiv_2505_11284/ProjectedGeodesic.lean`: Planar kinetic Hamiltonian, Levi-Civita Christoffel symbol bridge, and proof of Proposition 2.4.
- `Papers/arxiv_2505_11284/ModelExtremals.lean`: Projected Christoffel computation along `(0, t)`, proof of Corollary 2.5, Hörmander mixed-partial bracket generation (`satisfiesMixedPartialConditionOn_modelPsi`), length-three iterated Lie brackets, interior degeneracy for `1 ≤ b`, and the `b = 0` sharpness witness.
- `Papers/arxiv_2505_11284/MinimalityEstimates.lean`: Competing-curve integral characterization, coordinate bounds, exact square-root perturbation estimate (and refutation of the two-sided linear inequality in `main.tex:477`), and Liu–Sussmann weighted arc-length upper and lower bounds.
- `Papers/arxiv_2505_11284/Minimality.lean`: Length lower bound, monotone reparametrization rigidity, concatenation distance identity, and proof of Theorem 1.1.
- `Papers/arxiv_2505_11284/CutCorrection.lean`: Piecewise-linear cut-and-correction planar curves and their $L^2$-horizontal lifts, exact vertical drift computations, ambient and $M$-valued versions of Lemma 4.1, and the refutation of $\varepsilon$-independent $\xi > 0$ inside $M$.
- `Papers/arxiv_2505_11284/NonMinimality.lean`: Cut, middle-segment, and correction-rectangle length bounds, counterexample to the literal $3/4$ cut-integrand bound at $a = 0$, and proof of Theorem 1.2.
- `Papers/arxiv_2505_11284/MainResults.lean`: Combined strictly abnormal degenerate geodesic theorem, Example 1.3 (`b = 10`), and metric-dependence witness exhibiting loss of local geodesicity under a change of metric.

## Statement Discrepancies

See `## Formalization Notes` for four localized statement and proof-step discrepancies documented with compiling counterexamples on the paper's model manifold and their repaired formal statements, together with boundary notes for `a = 0` and `b = 0`.
