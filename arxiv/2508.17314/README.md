# Extension of a Problem of Euler in the Lorentz--Minkowski Plane (`arXiv:2508.17314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Muhittin Evren Aydin and Rafael López**, *"Extension of a problem of Euler in Lorentz-Minkowski plane"* (`arXiv:2508.17314v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` or conjecture assumptions.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing

> Muhittin Evren Aydin and Rafael López, *"Extension of a problem of Euler in Lorentz-Minkowski plane"*, `arXiv:2508.17314v1` (`stationary-curves-minkowski-v5.tex`), *Expositiones Mathematicae*, DOI: `10.1016/j.exmath.2026.125811`.

Each item below cites the compiled TeX location in `arXiv:2508.17314v1`, explains the mathematical point under the paper's standing assumptions, and lists both the compiling counterexample theorem and the amended theorem proved under standard Lean axioms in `namespace Papers.arxiv_2508_17314`.

---

### 1. Sign of $\alpha$ in the Variational Euler--Lagrange Equation on $\mathcal{C}^-$

- **Source location**: Section 1, Eq. (3) (line 85) and Section 2, Eq. (7) (lines 126--133; see also lines 143--145 for timelike graphs) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**: For a spacelike graph $\gamma(x) = (x, y(x))$ in $\mathcal{C}^-$ ($x^2 - y(x)^2 < 0$, $y'(x)^2 < 1$), the energy integrand $J(x, y, y') = (y^2 - x^2)^{\alpha/2}\sqrt{1 - y'^2}$ satisfies
  $$\frac{\partial J}{\partial y} = \alpha y (y^2 - x^2)^{\alpha/2 - 1}\sqrt{1 - y'^2},$$
  so the Euler--Lagrange equation $\frac{\partial J}{\partial y} = \frac{d}{dx}\!\left(\frac{\partial J}{\partial y'}\right)$ reduces to
  $$\kappa = -\alpha \frac{\langle N, \gamma\rangle}{\langle \gamma, \gamma\rangle} = +\alpha \frac{\langle N, \gamma\rangle}{|\langle \gamma, \gamma\rangle|},$$
  which has the opposite sign in $\alpha$ relative to Definition 1.1 (Eq. (4), $\kappa = -\alpha \langle N, \gamma\rangle / |\langle \gamma, \gamma\rangle|$). On $\mathcal{C}^+$ ($\langle \gamma, \gamma\rangle > 0$), variational stationarity of $E_\alpha$ coincides with Definition 1.1 verbatim. All subsequent classification results in Sections 2--4 study Definition 1.1 directly.
- **Counterexample**: `Papers.arxiv_2508_17314.counterexample_spacelikeGraph_negLorentzCone` (`Papers/arxiv_2508_17314/EulerLagrange.lean`) — the upper unit hyperbolic circle $y(x) = \sqrt{1 + x^2}$ on $[-1, 1]$ lies in $\mathcal{C}^-$ and satisfies Definition 1.1 for $\alpha = 1$, is action-stationary (`TauCeti.IsActionStationary`) for `spacelikeGraphLagrangian (-1)`, and is not action-stationary for `spacelikeGraphLagrangian 1`.
- **Sharp formulation**: `Papers.arxiv_2508_17314.isActionStationary_spacelikeGraphLagrangian_posLorentzCone_iff`, `Papers.arxiv_2508_17314.isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff`, and `Papers.arxiv_2508_17314.isActionStationary_timelikeGraphLagrangian_iff` (`Papers/arxiv_2508_17314/EulerLagrange.lean`).

---

### 2. Straight Lines at $\alpha = 0$ in Proposition 2.3(1)

- **Source location**: Section 2, Proposition 2.3(1) (lines 186 and 201) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**: Proposition 2.3(1) states that non-degenerate straight lines crossing $(0, 0)$ are the only straight lines that are $\alpha$-stationary curves, for any value of $\alpha$. When $\alpha = 0$, Eq. (4) simplifies to $\kappa = 0$ (as noted in Section 3, line 345), which holds for every non-degenerate affine straight line avoiding $\mathcal{C}$ regardless of whether it passes through $(0, 0)$.
- **Counterexample**: `Papers.arxiv_2508_17314.counterexample_affineLineParam_alpha_zero` (`Papers/arxiv_2508_17314/ConstantCurvature.lean`) — the horizontal spacelike straight line $\gamma(s) = (s, 1)$ on $(-1/2, 1/2)$ lies in $\mathcal{C}^-$, is $0$-stationary, and never crosses $(0, 0)$.
- **Sharp formulation**: `Papers.arxiv_2508_17314.isAlphaStationaryOn_affineLineParam_iff` (for $\alpha \ne 0$) and `Papers.arxiv_2508_17314.isAlphaStationaryOn_zero_affineLineParam` (for $\alpha = 0$) (`Papers/arxiv_2508_17314/ConstantCurvature.lean`).

---

### 3. Lower-Cone Component of $\mathcal{C}_\delta$ in Theorem 2.4

- **Source location**: Section 2, definition of $\mathcal{C}_\delta$ and Theorem 2.4 (lines 248--256) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**: Line 249 defines a set $S \subset \mathbb{L}^2$ to be far away from the lightlike cone if $S \subset \mathcal{C}_\delta := \{(x, y) \in \mathbb{L}^2 : x^2 - (y - \delta)^2 < 0\}$ for some $\delta > 0$. On the upper half-plane $y \ge \delta$, $\mathcal{C}_\delta^+ = \{(x, y) : y - \delta > |x|\}$ separates $S$ strictly from $\mathcal{C}$ (and matches the causal future $J^+((0, \delta))$). On the lower half-plane $y < 0$, however, shifting by $(0, +\delta)$ widens the cone to $y < \delta - |x|$, which contains the entire lower timelike cone $\mathcal{C}^- \cap \{y < 0\}$ up to its null boundary; reflection $(x, y) \mapsto (x, -y)$ maps $\mathcal{C}^- \cap \{y < -\delta - |x|\}$ (i.e. $J^-((0, -\delta))$) rather than $\mathcal{C}_\delta \cap \{y < 0\}$ into $\mathcal{C}_\delta^+$.
- **Counterexample**: `Papers.arxiv_2508_17314.counterexample_literalShiftedCone_alpha_one` (`Papers/arxiv_2508_17314/MaximumPrinciple.lean`) — the lower unit hyperbolic circle $\gamma(s) = (\sinh s, -\cosh s)$ is a properly immersed $1$-stationary spacelike curve on $\mathbb{R}$ contained in both $\mathcal{C}^-$ and `literalShiftedCone 1`, with $\alpha = 1 \not> 1$.
- **Sharp formulation**: `Papers.arxiv_2508_17314.one_lt_of_isAlphaStationaryOn_upperShiftedCone` (on $\mathcal{C}_\delta^+$) and `Papers.arxiv_2508_17314.one_lt_of_isAlphaStationaryOn_farFromLightlikeCone` (on the reflection-symmetric locus $|y| - |x| > \delta$) (`Papers/arxiv_2508_17314/MaximumPrinciple.lean`).

---

### 4. Timelike Exponent Shift Under Lightlike-Cone Inversion $\Psi$ in Theorem 3.2

- **Source location**: Section 3, line 301, Theorem 3.2 (lines 331--337), and Example (4) (line 352) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**: On $\mathcal{C}^-$, $\langle p, p\rangle < 0$, so $\Psi(p) = p / \langle p, p\rangle$ interchanges the upper and lower components of $\mathcal{C}^-$ (`coneInversion_hyperbolicCircle`, matching lines 340 and 349). Furthermore, Theorem 3.2 states uniformly for all non-degenerate curves that $\Psi$ sends $\alpha$-stationary curves to $(2 - \alpha)$-stationary curves in $\mathcal{C}^-$ and $(-2 - \alpha)$-stationary curves in $\mathcal{C}^+$. While this holds for all spacelike curves, reducing the timelike case via $\Phi(x, y) = (y, x)$ swaps $\mathcal{C}^-$ and $\mathcal{C}^+$ because $\Psi(\Phi(p)) = -\Phi(\Psi(p))$, so for timelike curves the shifts are reversed: $\alpha \mapsto -2 - \alpha$ in $\mathcal{C}^-$ and $\alpha \mapsto 2 - \alpha$ in $\mathcal{C}^+$. Consequently, in Example (4) (line 352), the image under $\Psi$ of the $0$-stationary vertical timelike line $x = 1$ on $|y| < 1$ ($\mathcal{C}^+$) is $2$-stationary (`2 - 0 = 2`, matching Proposition 2.3(3a)), while on $|y| > 1$ ($\mathcal{C}^-$) its image branches are $(-2)$-stationary.
- **Counterexamples**: `Papers.arxiv_2508_17314.counterexample_coneInversion_timelike_posLorentzCone` and `Papers.arxiv_2508_17314.counterexample_coneInversion_timelike_negLorentzCone` (`Papers/arxiv_2508_17314/ConeInversion.lean`).
- **Sharp formulation**: `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff`, `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff`, `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_timelike_negLorentzCone_iff`, `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_timelike_posLorentzCone_iff`, and `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneInversion_verticalLine_posLorentzCone` (`Papers/arxiv_2508_17314/ConeInversion.lean`).

---

### 5. Radial Straight-Line Branch in Theorems 4.3, 4.5, and Corollary 4.6(2)

- **Source location**: Section 4, Theorem 4.3 (lines 432--439), Theorem 4.5 (lines 529--537), and Corollary 4.6(2) (lines 559--563) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**: Writing a curve in hyperbolic polar graph form $s \mapsto \rho(s)(\cosh s, \sinh s)$ in $\mathcal{C}^+$ (or $s \mapsto \rho(s)(\sinh s, \cosh s)$ in $\mathcal{C}^-$) requires non-constant hyperbolic angle, i.e. $\langle N, \gamma\rangle \ne 0$. Radial straight lines through $(0, 0)$ — spacelike rays in $\mathcal{C}^+$ such as $t \mapsto (t, 0)$ ($t > 0$) and timelike rays in $\mathcal{C}^-$ such as $t \mapsto (0, t)$ ($t > 0$) — have constant hyperbolic angle, satisfy $\kappa = 0$ and $\langle N, \gamma\rangle = 0$ (hence are $\alpha$-stationary for every $\alpha \in \mathbb{R}$, as noted in Example 2.2(1)), and are mapped onto radial straight lines through $(0, 0)$ by $\Psi$.
- **Counterexamples**: `Papers.arxiv_2508_17314.counterexample_radial_spacelike_pos` (`Papers/arxiv_2508_17314/SpacelikePosClassification.lean`), `Papers.arxiv_2508_17314.counterexample_radial_timelike_neg` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`), and `Papers.arxiv_2508_17314.counterexample_coneInversion_origin_spacelike_line` (`Papers/arxiv_2508_17314/MixedCausalCurves.lean`).
- **Sharp formulation**: `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_spacelikePosModel` (`Papers/arxiv_2508_17314/SpacelikePosClassification.lean`), `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_timelikeNegModel` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`), and `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_coneInversion_affineLineParam_posLorentzCone` (`Papers/arxiv_2508_17314/MixedCausalCurves.lean`).

---

### 6. Parameter Bound at $\alpha = 1$ and Shifted-Cone Direction in Theorem 4.4

- **Source location**: Section 4, Theorem 4.4 (Eq. (15), lines 495--515) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**:
  1. For $\alpha = 1$, $\gamma(s) = e^{c s}(\cosh s, \sinh s)$ in $\mathcal{C}^+$ satisfies $\langle \gamma'(s), \gamma'(s)\rangle = (c^2 - 1)e^{2cs}$, so $\gamma$ is timelike if and only if $c^2 < 1$ (matching Theorem 4.1 via $\Phi$), rather than $c > 1$ (for $c > 1$ the curve is spacelike).
  2. In Theorem 4.4(1) ($\alpha > 1$, line 505), applying $\Phi(x, y) = (y, x)$ to the vertical cone translation $(0, 2^{1/(1-\alpha)}) + \mathcal{C}$ of Theorem 4.1(1) yields the horizontal translation $(2^{1/(1-\alpha)}, 0) + \mathcal{C}$; no vertical translation $(0, b) + \mathcal{C}$ is asymptotic to both branches.
- **Counterexamples**: `Papers.arxiv_2508_17314.counterexample_timelikePos_c_gt_one` and `Papers.arxiv_2508_17314.counterexample_timelikePos_vertical_asymptote` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`).
- **Sharp formulation**: `Papers.arxiv_2508_17314.isTimelikeCurveOn_timelikePosModel`, `Papers.arxiv_2508_17314.exists_isometry_smul_timelikePosModel`, and `Papers.arxiv_2508_17314.tendsto_timelikePosModel_horizontal_cone_dist` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`).

---

### 7. Exponential Branch Exponent and Limit Locus in Theorem 4.5

- **Source location**: Section 4, Theorem 4.5 (Eq. (16), lines 529--545) of `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`).
- **Mathematical note**:
  1. In Eq. (16) (line 534), transporting Eq. (12) of Theorem 4.3 via $\Phi$ places the exponential profile $\rho(s) = e^{c s}$ ($c^2 > 1$) at $\alpha = -1$ (matching Theorem 4.5(3)), rather than $\alpha = 1$.
  2. In Theorem 4.5(2) ($-1 < \alpha < 0$, line 541), as $s \to +\infty$ the curve approaches the lightlike cone $\mathcal{C}$ tangentially at $(2^{-\alpha/(\alpha+1)}, 2^{-\alpha/(\alpha+1)}) \in \mathcal{C}$ (which lies on $\partial\mathcal{C}^-$ rather than in $\mathcal{C}^-$).
- **Counterexamples**: `Papers.arxiv_2508_17314.counterexample_timelikeNeg_alpha_one` and `Papers.arxiv_2508_17314.tendsto_timelikeNegModel_atTop_of_gt_neg_one` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`).
- **Sharp formulation**: `Papers.arxiv_2508_17314.isAlphaStationaryOn_timelikeNegModel` and `Papers.arxiv_2508_17314.exists_radial_or_isometry_smul_timelikeNegModel` (`Papers/arxiv_2508_17314/TimelikeClassification.lean`).

## Source & Attribution

- **Title**: *Extension of a problem of Euler in Lorentz-Minkowski plane*
- **Author(s)**: Muhittin Evren Aydin, Rafael López
- **Copyright**: Copyright © 2026 Muhittin Evren Aydin, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17314 (`arXiv:2508.17314v1`); DOI: https://doi.org/10.1016/j.exmath.2026.125811; *Expositiones Mathematicae*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint `arXiv:2508.17314v1`. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, example, proposition, theorem, corollary, and proof in `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`) is formalized inside `namespace Papers.arxiv_2508_17314` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), bridged directly to canonical shared geometry and variational carriers (`TauCeti.Manifold.minkowskiMetric2`, `TauCeti.Manifold.minkowskiTimeOrientation2`, `TauCeti.Manifold.CausalLe`, `TauCeti.lorentzForm`, `TauCeti.minkowskiNormSq`, `PseudoEuclidean.signedBilinForm`, `TauCeti.BilinForm.IsIsometry`, `TauCeti.Manifold.IsSpacelikeVec`, `TauCeti.Manifold.IsTimelikeVec`, `TauCeti.lagrangianAction`, `TauCeti.IsActionStationary`, `IsProperMap`, `Collinear`, and `segment`). Minor statement discrepancies in `arXiv:2508.17314v1` are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

All modules are re-exported by [`Papers/arxiv_2508_17314.lean`](Papers/arxiv_2508_17314/):

| Module | Source Coverage (`arXiv:2508.17314v1`) | Highlights |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2508_17314/Defs.lean) | Section 1 (lines 73--82), Section 2 (lines 248--257), Section 3 (lines 274--277, 311--312) | Lorentz--Minkowski metric $\langle \cdot, \cdot\rangle = dx^2 - dy^2$ bridged to `minkowskiMetric2` and `lorentzForm`; cones $\mathcal{C}$, $\mathcal{C}^-$, $\mathcal{C}^+$ and their four connected components; shifted cones and `CausalLe` future bridge; $\Phi(x, y) = (y, x)$, reflections, boosts, and $O(1, 1)$ classification (`isIsometry_lorentzPlaneBilin_iff`). |
| [`MovingFrame.lean`](Papers/arxiv_2508_17314/MovingFrame.lean) | Section 1 (Eq. (1), Definition 1.1, Eq. (4)) & Section 2 (Eqs. (5), (8), Remark 2.1) | $C^2$ spacelike, timelike, and non-degenerate curves; $C^1$ spacelike curves; Lorentzian moving frame $(T, N)$, geodesic curvature $\kappa$, Frenet/Weingarten equations; `IsAlphaStationaryOn` and invariance under reparametrizations, $O(1, 1)$, and dilations; real and `ENNReal` $\alpha$-energy functionals. |
| [`ConstantCurvature.lean`](Papers/arxiv_2508_17314/ConstantCurvature.lean) | Section 2 (lines 158--232), Example 2.2, Proposition 2.3 | Affine straight lines, hyperbolic circles $\mathbb{H}^1(p_0; r)$, and pseudocircles $\mathbb{S}^1_1(p_0; r)$; Example 2.2 and complete bidirectional classification of constant-curvature $\alpha$-stationary curves (`isAlphaStationaryOn_affineLineParam_iff`, `isAlphaStationaryOn_hyperbolicCircleParam_negLorentzCone_iff`, `isAlphaStationaryOn_hyperbolicCircleParam_posLorentzCone_iff`, `isAlphaStationaryOn_pseudocircleParam_posLorentzCone_iff`, `isAlphaStationaryOn_pseudocircleParam_negLorentzCone_iff`). |
| [`EulerLagrange.lean`](Papers/arxiv_2508_17314/EulerLagrange.lean) | Section 1 (Eq. (3)) & Section 2 (Eqs. (6)--(7), lines 114--146) | Variational derivation of the Euler--Lagrange equations for spacelike and timelike graphs via `TauCeti.lagrangianAction` and `TauCeti.IsActionStationary` (`isActionStationary_spacelikeGraphLagrangian_posLorentzCone_iff`, `isActionStationary_spacelikeGraphLagrangian_negLorentzCone_iff`, `isActionStationary_timelikeGraphLagrangian_iff`). |
| [`MaximumPrinciple.lean`](Papers/arxiv_2508_17314/MaximumPrinciple.lean) | Section 2 (lines 244--267), Theorem 2.4, Remark 2.5 | Shifted curvature operator $\overline{\kappa}$, tangential comparison principle (`shiftedAlphaCurvature_graph_le_of_tangent`), non-existence of closed spacelike curves (`ne_endpoints_of_isSpacelikeC1On`), sharp $\alpha > 1$ bound (`one_lt_of_isAlphaStationaryOn_upperShiftedCone`, `one_lt_of_isAlphaStationaryOn_farFromLightlikeCone`), and Remark 2.5. |
| [`Transformations.lean`](Papers/arxiv_2508_17314/Transformations.lean) | Section 3, Theorem 3.1 & Hyperbolic Polar ODEs (Eqs. (9)--(10), lines 274--328) | Lightlike-cone reflection duality `isAlphaStationaryOn_coneSymmetry_comp_iff`, hyperbolic polar coordinates on $\mathcal{C}^-$ and $\mathcal{C}^+$, polar curvature formulas, and second-order ODE characterizations in all four causal/cone regimes. |
| [`ConeInversion.lean`](Papers/arxiv_2508_17314/ConeInversion.lean) | Section 3, Theorem 3.2 (lines 299--344) & Examples (1)--(4) (lines 345--353) | Lightlike-cone inversion $\Psi(p) = p / \langle p, p\rangle$ (`coneInversion`), preservation of causal character, conformal stationarity exponent shifts across all four spacelike/timelike cone regimes, and inversion of circles and horizontal/vertical lines. |
| [`SpacelikeClassification.lean`](Papers/arxiv_2508_17314/SpacelikeClassification.lean) | Section 4, Theorem 4.1 (Eq. (11)) & Remark 4.2 (lines 363--428) | Local Grönwall zero-set dichotomy, explicit models `spacelikeNegModel`, complete classification up to $O(1, 1)$, positive dilations, and $C^2$ reparametrizations (`exists_isometry_smul_spacelikeNegModel`), all four asymptotic regimes, and Remark 4.2 separation from $\mathcal{C}$. |
| [`SpacelikePosClassification.lean`](Papers/arxiv_2508_17314/SpacelikePosClassification.lean) | Section 4, Theorem 4.3 (Eq. (12), lines 432--488) | Radial normal-support dichotomy, explicit models `spacelikePosModel` on `spacelikePosDomain`, complete radial-or-model classification (`exists_radial_or_isometry_smul_spacelikePosModel`), and asymptotics in all four regimes. |
| [`TimelikeClassification.lean`](Papers/arxiv_2508_17314/TimelikeClassification.lean) | Section 4, Theorem 4.4 (Eq. (15)) & Theorem 4.5 (Eq. (16), lines 490--555) | Complete classifications and asymptotic geometry of $\alpha$-stationary timelike curves in $\mathcal{C}^+$ (`exists_isometry_smul_timelikePosModel`) and $\mathcal{C}^-$ (`exists_radial_or_isometry_smul_timelikeNegModel`) via $\Phi$-duality. |
| [`MixedCausalCurves.lean`](Papers/arxiv_2508_17314/MixedCausalCurves.lean) | Section 4, Corollary 4.6 (lines 557--564) & Example 4.7 + Fig. 6 (lines 566--584) | Classification of lightlike-cone inverses of spacelike straight lines in $\mathcal{C}^-$ and $\mathcal{C}^+$, piecewise and globally $C^2$ $2\pi$-periodic closed mixed-causal-character $(-2)$-stationary curves crossing $\mathcal{C}$ orthogonally, and $\alpha > 0$ mixed-causal-character curves asymptotic to the coordinate axes. |
| [`EnergyMaximization.lean`](Papers/arxiv_2508_17314/EnergyMaximization.lean) | Section 5, Theorem 5.1 (lines 586--610) | Null-coordinate AM--GM comparison engine and global maximization (with equality characterization) of $E_\alpha$ by the segment $S_{12}$ for collinear $P_1, P_2 \in \mathcal{C}^+$ with $0 \notin S_{12}$ (`lorentzAlphaEnergy_le_segmentCurve_of_zero_notMem`). |
| [`OriginCrossingEnergy.lean`](Papers/arxiv_2508_17314/OriginCrossingEnergy.lean) | Section 5, Theorem 5.2 (lines 612--628) | Origin-crossing collinear energy maximization for $\alpha > -1$ (with equality characterization) and divergence / unboundedness / non-existence of finite-energy maximizers for $\alpha \le -1$ (`not_exists_finite_maximizer_of_zero_mem`). |
