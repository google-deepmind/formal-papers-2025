# Formalization of *Bounds of sub-triangles* (`arXiv:2505.03749v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Amalia Adlerteg and Linus Carlsson, *Bounds of sub-triangles* (`arXiv:2505.03749v1`), proving every mathematical construction, lemma, theorem, and corollary in the compiled LaTeX source `Manuscript.tex` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or megatheorems.

## Source & Attribution

- **Title**: *Bounds of sub-triangles*
- **Author(s)**: Amalia Adlerteg, Linus Carlsson
- **Copyright**: Copyright © 2025 Amalia Adlerteg, Linus Carlsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03749 (`arXiv:2505.03749v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2505_03749` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Analytic proof of Theorem 5**: In `Manuscript.tex:324–334`, the authors bound $\hat{\gamma}(t)/\gamma(t) < 2.1652$ for $0 < t \le \arcsin(3/5)$ by inspecting a plot (`gamma_kvot.jpg`). `RegionOmegaTwo.lean` replaces that numerical plot inspection with a fully formal analytic proof using an antitone smooth envelope on $[0, \arcsin(3/5)]$ and explicit Taylor polynomial bounds on $\arctan$, proving $\gamma(z') \le \frac{216519}{100000}\gamma(z) < 2.1652\,\gamma(z)$.
- **Repaired Lemma 2**: Three imaginary coordinates in lines 226–228 of `Manuscript.tex` carry a typographical factor of $3$. `EquilateralOrbit.lean` formally disproves the literal misprinted list `S10Paper` (`erratum_S10Paper_not_disjoint_CUnion`, `erratum_S10Paper_ne_orbit_zEq`), proves the repaired orbit decomposition `orbit_zEq_eq` for `S10True`, and proves all downstream results on `S10True` (see [Formalization Notes](#formalization-notes)).
- **Introduction right-isosceles corollary (`Manuscript.tex:88–92`)**: Because $z_{\mathrm{right}} = \frac{1}{2} + \frac{1}{2}i \in C_1 \subseteq \Omega_1$, `OmegaOneInvariance.lean` proves both the tighter invariant bounds $[\arctan(\sqrt{3}/11), \arccos(-5/(2\sqrt{7}))]$ and the paper's scaled bounds $[\frac{3}{4}\arctan(\sqrt{3}/11), \frac{3}{2}\arccos(-5/(2\sqrt{7}))]$ for all angles in $\Gamma_{z_{\mathrm{right}}}$.
- **Empirical simulation illustrations (`Section 3.1–3.2`)**: The random-orbit simulation description (`some_point.jpg`, `z_eq.jpg`, `10_iterations.jpg`) contains computational illustrations rather than mathematical theorem claims and requires no separate Lean theorem.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2505.03749.lean`](Papers/arxiv_2505_03749/) | Root export importing all ten formalization modules |
| [`Defs.lean`](Papers/arxiv_2505_03749/Defs.lean) | Triangle space `Sigma`, ordered angles `alpha`/`beta`/`gamma`, `GL (Fin 2) ℝ` normalization maps `W_L`/`W_M`/`W_R`, `orbit`, `omega1`–`omega3`, `C1`–`C3`, `zEq`, `zRight`, `zGammaPrime`, `S10True`, `S10Paper` |
| [`SigmaAngles.lean`](Papers/arxiv_2505_03749/SigmaAngles.lean) | Coordinate bounds on `Sigma`, `0 < alpha ≤ beta ≤ gamma < π`, law of cosines/cotangent formulas, Euclidean disk characterizations of `C1`, `C2`, `C3` |
| [`TrisectionMaps.lean`](Papers/arxiv_2505_03749/TrisectionMaps.lean) | Verification of 4-step Möbius composition Eqs. (1)–(4), chamber formulas, invariance of `Sigma`, continuity of `W_L`, `W_M`, `W_R` |
| [`HyperbolicNonIncreasing.lean`](Papers/arxiv_2505_03749/HyperbolicNonIncreasing.lean) | `GL (Fin 2) ℝ` Poincaré isometry, unit-speed geodesics, Lemma 1 (`lm:non increasing`), periodic orbit of `{ω₁, ω₂, ω₃}`, invariance of `C₁ ∪ C₂ ∪ C₃` |
| [`EquilateralOrbit.lean`](Papers/arxiv_2505_03749/EquilateralOrbit.lean) | Transition table on `S10True`, repaired Lemma 2 (`orbit_zEq_eq`), `zGammaPrime ∈ orbit zEq`, literal `S10Paper` counterexamples |
| [`RegionOmegaOne.lean`](Papers/arxiv_2505_03749/RegionOmegaOne.lean) | Hyperbolic geodesic cones, `Omega1`, closedness of `Omega1` (`Manuscript.tex:285`), sharp lower/upper angle envelopes on `Omega1` |
| [`RegionOmegaOneOrbit.lean`](Papers/arxiv_2505_03749/RegionOmegaOneOrbit.lean) | Geodesic convexity helpers and coverage of `{ z ∈ Σ | 1 / 2 ≤ z.im }` by `Omega1` |
| [`OmegaOneInvariance.lean`](Papers/arxiv_2505_03749/OmegaOneInvariance.lean) | Geodesic splitting, closed-chamber gluing, 42 cone transitions, `orbit_subset_Omega1`, Theorem 4 (`theorem4_Omega1`), Introduction equilateral and right-isosceles corollaries |
| [`RegionOmegaTwo.lean`](Papers/arxiv_2505_03749/RegionOmegaTwo.lean) | `Omega2`, closedness, `Omega1 ∪ Omega2 = Sigma`, `(Omega1 ∩ Omega2).Nonempty`, analytic proof of Theorem 5 (`theorem5_Omega2`, `theorem5_Omega2_exists`) |
| [`GlobalBounds.lean`](Papers/arxiv_2505_03749/GlobalBounds.lean) | Eq. (5) hyperbolic distance formula (`eq5_hyperbolic_cosh_dist`) and global bound `global_angle_bound_on_Sigma` (`Manuscript.tex:82–84`) |

## Source Correspondence

| Compiled Source Item (`Manuscript.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Normalized triangle space $\Sigma$, angles $\alpha \le \beta \le \gamma$ (`75–76`, `102–106`) | `Sigma`, `alpha`, `beta`, `gamma`, `alpha_le_beta_of_mem_sigma`, `beta_le_gamma_of_mem_sigma` |
| Global general angle bound (`82–84`) | `global_angle_bound_on_Sigma` |
| Equilateral orbit angle bounds (`85–88`) | `equilateral_orbit_angle_bounds`, `zEq_orbit_angle_bounds` |
| Right-isosceles orbit angle bounds (`88–92`) | `right_isosceles_orbit_angle_bounds`, `zRight_orbit_angle_bounds` |
| Periodic orbit $\Gamma_\omega = \{\omega_1, \omega_2, \omega_3\}$ (`111–114`) | `orbit_omega1_eq`, `orbit_omega2_eq`, `orbit_omega3_eq` |
| 4-step Möbius normalization Eqs. (1)–(4) (`136–182`, Fig. `IMG_0295`–`0299`) | `f1Translation`–`f4Magnification`, `four_step_right_normalization`, `W_L`, `W_M`, `W_R` |
| Hyperbolic distance Eq. (5) (`203–204`) | `eq5_hyperbolic_cosh_dist` |
| Lemma 1 (Non-increasing property, `209–212`) | `dist_W_L_le`, `dist_W_M_le`, `dist_W_R_le` |
| Hyperbolic circles $C_1, C_2, C_3$ (`213`) | `circleRadius`, `C1`, `C2`, `C3`, `mem_C1_iff`, `mem_C2_iff`, `mem_C3_iff`, `orbit_subset_CUnion` |
| Lemma 2 (Equilateral orbit, `217–236`) | Repaired: `orbit_zEq_eq`, `disjoint_CUnion_S10True`; Disproofs: `erratum_S10Paper_not_disjoint_CUnion`, `erratum_S10Paper_ne_orbit_zEq` |
| Decomposition $\Sigma = \Omega_1 \cup \Omega_2$ with overlap (`280–283`) | `Omega1`, `Omega2`, `Omega1_union_Omega2_eq_Sigma`, `Omega1_inter_Omega2_nonempty` |
| Lemma 3 ($\Omega_1$ is closed, `284–287`) | `isClosed_Omega1` (also `isClosed_Omega2`) |
| Theorem 4 ($\Omega_1$ angle bound, `288–302`) | `theorem4_Omega1` |
| Theorem 5 ($\Omega_2$ angle bound, `303–334`, `gamma_kvot.jpg`) | `theorem5_Omega2_sharp`, `theorem5_Omega2`, `theorem5_Omega2_exists` |

## Formalization Notes

This note records typographical coordinate errors identified in the compiled LaTeX source `Manuscript.tex` (`arXiv:2505.03749v1`, Amalia Adlerteg and Linus Carlsson) together with their formal disproofs and repaired theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Typographical Coordinates in Lemma 2 (`Manuscript.tex:217–236`)

### Literal Source Statement (`Manuscript.tex:220–235`)
Lemma 2 states that the LE3 orbit of the equilateral triangle $z_{\mathrm{eq}} = \frac{1}{2} + \frac{\sqrt{3}}{2}i$ equals $\mathcal{C} \cup S_{10,\mathrm{paper}}$, where $\mathcal{C} \subseteq C_1 \cup C_2 \cup C_3$ and $S_{10,\mathrm{paper}}$ lists ten points (`Manuscript.tex:222–232`), including at lines 226–228:
$$\frac{13}{42} + \frac{3\sqrt{3}}{14}i, \qquad \frac{5}{14} + \frac{3\sqrt{3}}{14}i, \qquad \frac{7}{18} + \frac{3\sqrt{3}}{18}i.$$

### Formal Disproof of the Literal Text
Applying $W_{\mathrm{L}}$, $W_{\mathrm{M}}$, and $W_{\mathrm{R}}$ starting from $z_{\mathrm{eq}}$ produces an extra factor of $1/3$ in the imaginary parts of those three points: the actual points in $\Gamma_{\mathrm{eq}} \setminus (C_1 \cup C_2 \cup C_3)$ are
$$\frac{13}{42} + \frac{\sqrt{3}}{14}i, \qquad \frac{5}{14} + \frac{\sqrt{3}}{14}i, \qquad \frac{7}{18} + \frac{\sqrt{3}}{18}i.$$
Two compiling theorems in `Papers/arxiv_2505_03749/EquilateralOrbit.lean` establish under standard Lean axioms that the literal coordinate list `S10Paper` cannot satisfy Lemma 2:
- `Papers.arxiv_2505_03749.erratum_S10Paper_not_disjoint_CUnion`: the misprinted point $\frac{13}{42} + \frac{3\sqrt{3}}{14}i \in S_{10,\mathrm{paper}}$ lies inside the closed hyperbolic disk $C_1 \subseteq C_1 \cup C_2 \cup C_3$.
- `Papers.arxiv_2505_03749.erratum_S10Paper_ne_orbit_zEq`: there is no subset $C \subseteq C_1 \cup C_2 \cup C_3$ satisfying $\Gamma_{\mathrm{eq}} = C \cup S_{10,\mathrm{paper}}$, because $\frac{13}{42} + \frac{\sqrt{3}}{14}i \in \Gamma_{\mathrm{eq}}$ lies outside $(C_1 \cup C_2 \cup C_3) \cup S_{10,\mathrm{paper}}$.

### Sharp Repair and Downstream Formalization
Replacing those three misprinted imaginary parts with $\frac{\sqrt{3}}{14}$, $\frac{\sqrt{3}}{14}$, and $\frac{\sqrt{3}}{18}$ yields `S10True`, for which `Papers/arxiv_2505_03749/EquilateralOrbit.lean` proves:
- `Papers.arxiv_2505_03749.disjoint_CUnion_S10True`: all ten points of `S10True` lie strictly outside $C_1 \cup C_2 \cup C_3$.
- `Papers.arxiv_2505_03749.orbit_zEq_eq`: $\Gamma_{\mathrm{eq}} = (\Gamma_{\mathrm{eq}} \cap (C_1 \cup C_2 \cup C_3)) \cup S_{10,\mathrm{true}}$.

All downstream constructions and theorems (`Omega1`, `theorem4_Omega1`, `theorem5_Omega2`, `global_angle_bound_on_Sigma`, and the Introduction angle bounds) are proved on this repaired characterization.
