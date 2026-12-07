# Formalization of `arXiv:2502.16149v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Ashok Kumar, Hemangi Madhusudan Shah, and Bankteshwar Tiwari, *"The Funk–Finsler Structure in the Constant Curvature Spaces"* (`arXiv:2502.16149v1`).

## Scope

- **Theorem 1.2, spherical case ($\varepsilon = 1$)**: The spherical lower bound ($\varepsilon = 1$) in Theorem 1.2 (§1 and §4.2) is mathematically false and is formally disproved in `Papers.arxiv_2502_16149.thm1_3_spherical_disproof` and `Papers.arxiv_2502_16149.thm1_3_spherical_disproof_lt_one` (paired with the non-vacuity witness `Papers.arxiv_2502_16149.thm1_3_spherical_nonvacuity`). All other theorems (Theorem 1.1, Theorem 1.3, Theorem 3.1, Theorem 3.2, Theorem 4.1, Theorem 4.2, Proposition 4.1, Proposition 5.1, and Appendix §6) are logically independent of the spherical branch of Theorem 1.2 and are proved in full, with local typographical/algebraic repairs documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The Funk-Finsler Structure in the Constant Curvature Spaces*
- **Author(s)**: Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.16149 (`arXiv:2502.16149v1`); arXiv math.DG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### `Papers/arxiv_2502_16149/` (`namespace Papers.arxiv_2502_16149`)
- [Papers/arxiv_2502_16149.lean](Papers/arxiv_2502_16149/) — Umbrella module importing the five paper components.
- [Defs.lean](Papers/arxiv_2502_16149/Defs.lean) — `diskE`, `IsAdmissibleRadius`, `alphaMat`, `alphaInvMat`, `alphaNorm`, `betaVec`, `betaForm`, `funkFinsler`, `potentialFn`, `constCurvMetricMat`, `constCurvNorm`, explicit curvature and Zermelo expressions (`sCurvatureFormula`, `phiFn`, `psiFn`, `tauVec`, `zermeloC`, `zermeloHMat`, `zermeloWVec`), positivity, `‖β_ε‖²_α < 1`, Minkowski regularity, and `C^∞` Finsler smoothness.
- [SphericalFunk.lean](Papers/arxiv_2502_16149/SphericalFunk.lean) — §3 and Appendix §6: Equation (11), Klein ball radius Theorem 3.1 & Remark 3.1(i), spherical gnomonic chart & Remark 3.1(ii), arc-length integrals, unified `papadopoulosYamadaFunkDist ε r`, Busemann–Mayer directional derivative recovery, Theorem 3.2 (`thm3_1`), and Theorem 1.1 (`thm1_1`).
- [SprayAndSCurvature.lean](Papers/arxiv_2502_16149/SprayAndSCurvature.lean) — §4.1–§4.2: Riemannian Christoffel symbols (31), `1`-form covariant calculus (33)–(36), spray coefficients (39)–(41), projective flatness, repaired Equations (42)–(43) and Theorem 4.1 (`thm4_1`, with counterexamples), repaired Equation (44), Theorem 1.2 (`thm1_3_euclidean`, `thm1_3_hyperbolic`, spherical disproofs `thm1_3_spherical_disproof` / `thm1_3_spherical_disproof_lt_one` + `thm1_3_spherical_nonvacuity`), and repaired Proposition 4.1 (`prop4_2`, with `1 + ε * r ^ 2 ≠ 0`) and `prop4_2_errata_berwald_at_negOne_one`.
- [Curvature.lean](Papers/arxiv_2502_16149/Curvature.lean) — §4.2–§4.3: constant sectional curvature `-1` of `alphaMat r` (`alpha_isConstSectionalCurvatureRiemannianOn`), second covariant derivatives and `tauVec` (`randersCovDeriv2_alphaMat_betaVec_self`, `randersCovDeriv2_alphaMat_betaVec_skew`), Theorem 4.2 (`thm4_2_riemann`, `thm4_2_ricci_and_flag`), repaired Equation (58) (`flagCurvature_add_one_fourth_funkFinsler`) and counterexamples (`psi_errata_counterexample`, `eq_K_errata_counterexample`), Theorem 1.3 (`thm1_2_euclidean`, `thm1_2_hyperbolic`, `thm1_2_spherical`), and Remark 1.1 (`remark1_4_hyperbolic_negative_curvature_and_radial_completeness`).
- [Zermelo.lean](Papers/arxiv_2502_16149/Zermelo.lean) — §5: `zermeloC`, `zermeloHMat` (Equation (60)), repaired `zermeloWVec` (Equation (61)), `‖W‖_h = ‖β_ε‖_α < 1`, Randers reconstruction from Zermelo data (Proposition 5.1), defining navigation equation `h(ξ/F_ε - W) = 1`, and rational counterexample `eq_4_101A_errata_counterexample`.
- [Formalization Notes](#formalization-notes) — Detailed inventory of the refuted spherical $S$-curvature lower bound and local formula/hypothesis repairs.

### Reusable Foundations Added in `PaperLib/Geometry/Finsler/`
- [Curvature.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/Curvature.lean) — Finsler Riemann curvature endomorphism, Ricci curvature, flag curvature, scalar/constant flag curvature, constant-sectional-curvature Riemannian predicate, radial annihilation, and 2D scalar-flag curvature identity.
- [ProjectiveFlatness.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/ProjectiveFlatness.lean) — Landsberg, Berwald, Douglas, and (locally) projectively flat Finsler metrics, spray collinearity characterization, projective-change Riemann curvature formula, and Beltrami–Klein constant-curvature `-1` witness.
- [Randers.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/Randers.lean) — Smooth Randers norms/metrics, Busemann–Hausdorff volume density (Lemma 2.1), Levi–Civita Christoffel symbols and metric compatibility, and `1`-form covariant derivative tensors (`r_{ij}`, `s_{ij}`, `s^i_j`, `s_j`, `e_{ij}`, `b_{i|j|k}`).
- [RandersSpray.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/RandersSpray.lean) — Randers spray decomposition (Equations (37)–(38)) and Randers $S$-curvature formula (Equation (30)).
- [RandersCurvature.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/RandersCurvature.lean) — Closed-drift Randers Riemann and Ricci curvature formulas (Equations (47) and (50)) and non-Riemannian witnesses.
- [RandersRigidity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Finsler/RandersRigidity.lean) — Berwald, Douglas, Landsberg (`n ≥ 2`), and global/local projective flatness characterizations for Randers metrics (Propositions 2.1–2.3), plus a non-Berwald Douglas witness.

## Formalization Notes

This section records mathematical discrepancies identified during formalization of Ashok Kumar, Hemangi Madhusudan Shah, and Bankteshwar Tiwari, *"The Funk–Finsler Structure in the Constant Curvature Spaces"* (`arXiv:2502.16149v1`). Every disproof and counterexample below is formally proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1.2, Spherical Case (§1 and §4.2)

- **Compiled claim**: For the spherical Funk–Finsler metric $\mathcal{F}_1$ ($\varepsilon = 1$) on $(\mathbb{D}_E(r), \mathcal{F}_1)$, the $S$-curvature is bounded below by $\frac{3}{2}$ ($S_1 > \frac{3}{2}\mathcal{F}_1$ in the proof in §4.2).
- **Discrepancy**: While the Euclidean ($\varepsilon = 0$) and hyperbolic ($\varepsilon = -1$) parts of Theorem 1.2 hold (`Papers.arxiv_2502_16149.thm1_3_euclidean`, `Papers.arxiv_2502_16149.thm1_3_hyperbolic`), the spherical lower bound is false on $\mathbb{D}_E(r)$ for both $r = 1$ and $0 < r < 1$. In the repaired Equation (44) (`Papers.arxiv_2502_16149.sCurvature_sub_three_halves_funkFinsler`),
  $$S_1 - \frac{3}{2}\mathcal{F}_1 = \frac{3}{2(1+|x|^2)(1 - r^2|x|^2)D}\Bigl[D^2 + (r^2 - |x|^2)(1 + r^2)(1 + |x|^2)\bigl(\langle x, \xi \rangle^2 - |x|^2|\xi|^2\bigr)\Bigr],$$
  the second bracketed term is negative whenever $\xi$ is not radial ($\langle x, \xi \rangle^2 < |x|^2|\xi|^2$), and dominates $D^2$ near the boundary for inward-pointing non-radial directions.
- **Formal disproofs and non-vacuity witness**:
  - `Papers.arxiv_2502_16149.thm1_3_spherical_disproof`: at $r = 1$, $x = (4/5, 0) \in \mathbb{D}_E(1)$, $\xi = (-4, 5) \neq 0$, we have $\mathcal{F}_1(x, \xi) = 125/41$ and $S_1(x, \xi) = -2155/123$, while for the unit vector $\xi_0 = \frac{41}{125}\xi$ we have $\mathcal{F}_1(x, \xi_0) = 1$ and $S_1(x, \xi_0) = -431/75 < \frac{3}{2}$, refuting both universal lower bounds $S_1 \ge \frac{3}{2}\mathcal{F}_1$ and ($\mathcal{F}_1 = 1 \implies S_1 \ge \frac{3}{2}$).
  - `Papers.arxiv_2502_16149.thm1_3_spherical_disproof_lt_one`: at strict radius $r = 5/6 < 1$, $x = (2/3, 0) \in \mathbb{D}_E(5/6)$, $\xi = (-6, 24) \neq 0$, we have $\mathcal{F}_1(x, \xi) = 432/13$, $S_1(x, \xi) = 4392/91 < \frac{3}{2}\cdot\frac{432}{13} = 4536/91$, and for unit $\xi_0 = \frac{13}{432}\xi$, $S_1(x, \xi_0) = 61/42 < \frac{3}{2}$, refuting the lower bound even under $0 < r < 1$.
  - `Papers.arxiv_2502_16149.thm1_3_spherical_nonvacuity`: verifies joint non-vacuity of the standing spherical hypotheses at $r = 1$, $x = 0$, $\xi = (1, 0)$, where $\mathcal{F}_1(0, \xi) = 1$ and $S_1(0, \xi) = 3 > \frac{3}{2}$.
- **Downstream impact**: None. Theorem 1.3, Theorem 4.1, Theorem 4.2, Proposition 4.1, Proposition 5.1, and Appendix §6 are logically independent of the spherical branch of Theorem 1.2 and are formalized in full.

---

### Repairable Formula & Boundary Discrepancies

### 2. Missing Exponent $\epsilon^2$ in $\rho$ (Equation (42), §4.1)
- **Compiled claim**: Displays $\rho = \frac{1}{2}\log \frac{(r^2 - |x|^2)(1 - \epsilon r^2 |x|^2)}{r^2 (1 + \epsilon |x|^2)^2}$.
- **Repair & witness**: From $1 - \|\beta_\epsilon\|_\alpha^2$ (Equation (24)), the factor is $(1 - \epsilon^2 r^2 |x|^2)$ (as correctly differentiated in Equation (43)). Repaired in `zermeloC` / `Papers.arxiv_2502_16149.fderiv_half_log_zermeloC` and refuted at $\epsilon = -1$, $r = 1/2$, $x = (1/4, 0)$ in `Papers.arxiv_2502_16149.rho_errata_counterexample` ($21/25 \neq 13/15$).

### 3. Missing Factor $\epsilon$ in Theorem 4.1 Display (§4.1)
- **Compiled claim**: States $\mathbf{S}_\epsilon(x, \xi)$ with $(1 + \epsilon |x|^2)|\xi|^2 - 2\langle x, \xi \rangle^2$ in the numerator of the first term.
- **Repair & witness**: The covariant derivative calculation (Equations (34) and (39), and the final display in the proof of Theorem 4.1) gives $(1 + \epsilon |x|^2)|\xi|^2 - 2\epsilon \langle x, \xi \rangle^2$. Repaired in `sCurvatureFormula` / `Papers.arxiv_2502_16149.thm4_1` and refuted at $\epsilon = 0$, $r = 1$, $x = (1/2, 0)$, $\xi = (1, 0)$ in `Papers.arxiv_2502_16149.thm4_1_errata_counterexample` ($5/2 \neq 3$).

### 4. Missing Factor $3/2$ in Equation (44) (§4.2)
- **Compiled claim**: Writes $S_\epsilon - \frac{3}{2}\mathcal{F}_\epsilon = \frac{\epsilon}{(1 + \epsilon |x|^2)(1 - \epsilon^2 r^2 |x|^2) D} [\dots]$, omitting the scalar multiplier $3/2$.
- **Repair**: Proved with the exact prefactor $\frac{3\epsilon}{2(1 + \epsilon |x|^2)(1 - \epsilon^2 r^2 |x|^2)D}$ in `Papers.arxiv_2502_16149.sCurvature_sub_three_halves_funkFinsler`.

### 5. Missing Hypothesis $1 + \epsilon r^2 \neq 0$ in Proposition 4.1 (§4.2)
- **Compiled claim**: States without qualification on $r \le 1$ that $\mathcal{F}_\epsilon$ is a non-Berwaldian Douglas metric on $\mathbb{D}_E(r)$, and the proof writes $|x|^2 < r \le 1$ in place of $|x| < r \le 1$.
- **Repair & witness**: At $\epsilon = -1$ and $r = 1$, $1 + \epsilon r^2 = 0$, so $\beta_{-1} \equiv 0$ and $\mathcal{F}_{-1} = \alpha$ is Riemannian and hence Berwald (`Papers.arxiv_2502_16149.prop4_2_errata_berwald_at_negOne_one`). Under the sharp hypothesis $1 + \epsilon r^2 \neq 0$ (satisfied for $\epsilon \in \{0, 1\}$ and for $\epsilon = -1$ with $r < 1$), `Papers.arxiv_2502_16149.prop4_2` establishes that $\mathcal{F}_\epsilon$ is Douglas and non-Berwald.

### 6. Missing Factor $\epsilon$ in Displayed $\psi$ Proofs (§4.2 and §4.3)
- **Compiled claim**: In the proof of Theorem 4.2 (Equation (54)) and the proof of Theorem 1.3 (§4.3), the first bracketed term inside $\psi$ is printed as $(1 + |x|^2)|\xi|^2(3\epsilon r^2 - 2\epsilon |x|^2 + 1)$, omitting $\epsilon$ from $(1 + \epsilon |x|^2)$ (which appears correctly in the statement of Theorem 4.2).
- **Repair & witness**: Repaired in `psiFn` / `Papers.arxiv_2502_16149.randersCovDeriv2_alphaMat_betaVec_self`; refuted at $\epsilon = -1$, $r = 1/2$, $x = (1/4, 0)$, $\xi = (1, 0)$ in `Papers.arxiv_2502_16149.psi_errata_counterexample` ($-4096/675 \neq -2048/375$).

### 7. Missing Factor $|\xi|^2$ in Equation (58) (§4.3)
- **Compiled claim**: Displays $\mathbf{K} + \frac{1}{4}$ with factor $[1 + \epsilon(|x|^2|\xi|^2 - \langle x, \xi \rangle^2)]$ in the numerator, which is inhomogeneous under $\xi \mapsto \lambda \xi$.
- **Repair & witness**: Repaired to $[|\xi|^2 + \epsilon(|x|^2|\xi|^2 - \langle x, \xi \rangle^2)]$ in `Papers.arxiv_2502_16149.flagCurvature_add_one_fourth_funkFinsler` and refuted at $\epsilon = 1$, $r = 1$, $x = 0$, $\xi = (2, 0)$, $u = (0, 1)$ in `Papers.arxiv_2502_16149.eq_K_errata_counterexample` ($9/16 \neq 9/4$).

### 8. Missing Minus Sign in Zermelo Wind Formula (Equation (61), §5)
- **Compiled claim**: Displays $W = (W^i) = \left(\frac{(1+\epsilon r^2)(1+\epsilon |x|^2)}{1-\epsilon^2 r^2 |x|^2} x^i\right)$ without a minus sign, contradicting $W^i = -b^i / c$ earlier in §5.
- **Repair & witness**: Repaired with a minus sign in `zermeloWVec` / `Papers.arxiv_2502_16149.zermeloWVec_eq` / `Papers.arxiv_2502_16149.zermelo_navigation_eq`, and refuted at $\epsilon = 0$, $r = 1$, $x = (1/2, 0)$, $\xi = (1, 0)$ in `Papers.arxiv_2502_16149.eq_4_101A_errata_counterexample` (where the sign-omitted vector gives $h(\xi/\mathcal{F}_0 - W_{\mathrm{lit}}) = 0 \neq 1$).

### 9. Remark 1.1 Completeness Scope (§1)
- **Compiled claim**: Describes $(\mathbb{D}_E(r), \mathcal{F}_{-1})$ as a Cartan–Hadamard manifold solely from $\mathbf{K} < -\frac{1}{4}$.
- **Clarification**: In the formalized model (`0 < r ≤ 1`), `Papers.arxiv_2502_16149.remark1_4_hyperbolic_negative_curvature_and_radial_completeness` proves $\mathbf{K} < -\frac{1}{4} < 0$ and forward radial divergence $\lim_{t \to r^-} d(0, t u) = +\infty$ (forward radial completeness), while showing that for $0 < r < 1$ backward radial distances $d(t u, 0)$ remain uniformly bounded by $\log(2/\sqrt{1 - r^2})$ on $t \in [0, r)$ (backward-incompleteness unless $r = 1$).

### 10. Minor Typographical Notes
- Equation (12) (§3): displays $\sinh d_s(y, \mathfrak{a})$ in the denominator instead of $\sin d_s(y, \mathfrak{a})$ (cf. Equation (3) in §1 and Equation (65) in §6).
- Appendix §6 (displays for $\tan d_s(x, \mathfrak{a})$ and Equation (63)): writes $1 + x^2$ instead of $1 + |x|^2$.
