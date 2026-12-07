# Improved Berezin–Li–Yau Inequality and Kröger Inequality and Consequences

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zaihui Gan, Renjin Jiang, and Fanghua Lin**, *Improved Berezin-Li-Yau
inequality and Kröger inequality and consequences* (`arXiv:2507.20330v2`, 2025). Every definition,
lemma, remark, theorem, and corollary in the preprint is formalized on canonical Euclidean,
Sobolev, and variational spectral carriers and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with two repairable numerical constant discrepancies in
Sections 1–2 documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

Two repairable numerical constant discrepancies were identified in Sections 1–2 of
`arXiv:2507.20330v2` (`BLYK_2025_.tex`). Both arise from elementary constant evaluations, admit
sharp closed-form repairs proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and leave the qualitative and asymptotic conclusions of the paper intact. Section 3
(Theorem 1.3, Theorem 3.1, and Corollary 1.4) contains no discrepancies.

1. **Eq. (1.12)**: In dimension $n \ge 2$, the sharp diameter bound on
   $I(\Omega)$ is $\frac{n}{2(n+1)}\,\mathrm{diam}(\Omega)^2\,|\Omega|$ (`momentOfInertia_le_jung_diam_sq`)
   rather than $\frac{1}{4}\,\mathrm{diam}(\Omega)^2\,|\Omega|$, as witnessed by three disjoint open
   balls near the vertices of a triangle (`exists_counterexample_momentOfInertia_quarter_diam_sq`).
2. **Line 962 & Eq. (1.14)**: The quadratic integral on `BLYK_2025_.tex:962`
   evaluates to $\frac{1}{48} J_1^3$ rather than $\frac{5}{48} J_1^3$
   (`counterexample_line962_integral_five_div_48`), and for $n \ge 3$ the sharp Theorem 2.4 bound
   exceeds the literal $\frac{5n(n+2)}{96}$ formula for large $\lambda$
   (`counterexample_dirichlet1_not_le_dirichlet2_paper_const`). Replacing $\frac{5n(n+2)}{96}$ by
   $\frac{n(n+2)}{96}$ in `repairedDirichletImprovementConst` restores Theorem 1.1 and Theorem 2.8
   for all $n \ge 3$, while $n = 2$, Theorem 2.4, Corollary 2.7, Corollary 1.2, and all Section 3
   Neumann results hold verbatim.

---

### 1. Moment-of-Inertia Diameter Constant in Eq. (1.12)

- **Location in `arXiv:2507.20330v2`**: `BLYK_2025_.tex:283-288` (Eq. (1.12))
  and `BLYK_2025_.tex:445`.
- **Source statement**: For a bounded nonempty open set $\Omega \subseteq \mathbb{R}^n$, Eq. (1.12)
  writes
  $$I(\Omega) \le \frac{1}{4}\,\mathrm{diam}(\Omega)^2\,|\Omega|, \qquad
    J_1(\Omega) := \frac{|\Omega|^{1/2}}{2\,I(\Omega)^{1/2}} \ge \frac{1}{\mathrm{diam}(\Omega)}.$$
- **Analysis**: In dimension $n = 1$, a bounded interval $(a, b)$ of length $d = b - a$ has
  $I((a, b)) = \frac{1}{12} d^3 < \frac{1}{4} d^2 |(a, b)|$, and a two-point discrete distribution
  achieves $\frac{1}{4} d^2$. In dimension $n \ge 2$, however, the Euclidean circumradius of a set
  of diameter $d$ can reach the Jung radius $R_n = d \sqrt{\frac{n}{2(n+1)}} > \frac{d}{2}$. While
  an open regular $n$-simplex $\Delta_n \subseteq \mathbb{R}^n$ has normalized moment of inertia
  $\frac{I(\Delta_n)}{\mathrm{diam}(\Delta_n)^2\,|\Delta_n|} = \frac{n}{2(n+1)(n+2)} \le \frac{1}{12} < \frac{1}{4}$,
  a domain concentrated near the vertices of a regular simplex (in Lean, three disjoint open balls
  near the vertices of an equilateral triangle) has normalized moment of inertia approaching
  $\frac{1}{3} > \frac{1}{4}$ as the ball radius shrinks, and correspondingly
  $J_1(\Omega) < \frac{1}{\mathrm{diam}(\Omega)}$.
- **Counterexample & non-vacuity theorems (proved under standard Lean axioms)**:
  - Disproof for every $n \ge 2$:
    `Papers.arxiv_2507_20330.exists_counterexample_momentOfInertia_quarter_diam_sq`
    (`SpectralPreliminaries.lean`).
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2507_20330.exists_bounded_nonempty_open_domain`
    (`SpectralPreliminaries.lean`).
- **Formalization**:
  - Jung circumradius upper bound for all $n \ge 1$:
    $$I(\Omega) \le \frac{n}{2(n+1)}\,\mathrm{diam}(\Omega)^2\,|\Omega|, \qquad
      J_1(\Omega) \ge \sqrt{\frac{n+1}{2n}}\,\frac{1}{\mathrm{diam}(\Omega)},$$
    formalized as `Papers.arxiv_2507_20330.momentOfInertia_le_jung_diam_sq` and
    `Papers.arxiv_2507_20330.inertiaRatioJ1_ge_jung_diam` (`SpectralPreliminaries.lean`), together
    with the dimension-free center-of-mass identity bound
    $I(\Omega) \le \frac{1}{2}\,\mathrm{diam}(\Omega)^2\,|\Omega|$ in
    `Papers.arxiv_2507_20330.momentOfInertia_le_half_diam_sq` (`GeometryAndSpectral.lean`).
- **Downstream impact**: None of the numbered lemmas, theorems, or corollaries in
  `arXiv:2507.20330v2` invoke the diameter inequality of Eq. (1.12); all spectral bounds are stated
  directly in terms of $J_1(\Omega)$.

---

### 2. Beta-Integral Prefactor on Line 962 and Constant $C_1(n)$ in Eq. (1.14)

- **Location in `arXiv:2507.20330v2`**: `BLYK_2025_.tex:960-962` and `BLYK_2025_.tex:301-306`
  (Eq. (1.14), referenced in Theorem 1.1 and Theorem 2.8).
- **Source statement**: In the $n \ge 3$ derivation of Theorem 1.1 from the implicit-shift bound of
  Theorem 2.4, `BLYK_2025_.tex:960-962` bounds $r^{n-1}$ from below on
  $[\sqrt{\lambda} - J_1/2, \sqrt{\lambda}]$ and evaluates the remaining quadratic integral as
  $$\int_{\sqrt{\lambda} - J_1/2}^{\sqrt{\lambda}}
      (\sqrt{\lambda} - r)\!\left(r - \sqrt{\lambda} + \frac{J_1}{2}\right) dr
    = \frac{5}{48}\,J_1^3,$$
  which yields the prefactor $\frac{5n(n+2)}{96}$ in the $n \ge 3$ branch of $C_1(n)$ in
  Eq. (1.14) (`BLYK_2025_.tex:304`):
  $$C_1(n)_{\mathrm{source}}
    = \frac{5n(n+2)}{96}\,(1 - q_n)^{n-1}\,(2 - q_n), \qquad
    q_n := \frac{\sqrt{n+2}}{8\sqrt{n}\,\Gamma(1 + n/2)^{2/n}} \quad (n \ge 3).$$
- **Analysis**: Substituting $u = \sqrt{\lambda} - r \in [0, J_1/2]$ gives
  $$\int_{\sqrt{\lambda} - J_1/2}^{\sqrt{\lambda}}
      (\sqrt{\lambda} - r)\!\left(r - \sqrt{\lambda} + \frac{J_1}{2}\right) dr
    = \int_0^{J_1/2} u\!\left(\frac{J_1}{2} - u\right) du
    = \frac{1}{6}\!\left(\frac{J_1}{2}\right)^3
    = \frac{1}{48}\,J_1^3$$
  (whereas $\frac{5}{48} J_1^3$ equals $\int_0^{J_1/2} u(\frac{3}{2} J_1 - 2u)\,du$). Moreover, this
  factor-of-$5$ inflation is not merely an artifact of the proof: as $\lambda \to \infty$, the
  bathtub shift $t_0(\lambda)$ in Theorem 2.4 satisfies
  $\sqrt{\lambda} - t_0(\lambda) = J_1/2 + O(\lambda^{-1/2})$,
  so the correction term in Theorem 2.4 is asymptotically
  $$\frac{n}{12}\,\frac{\omega(n)|\Omega|}{(2\pi)^n}\,J_1(\Omega)^2\,\lambda^{n/2}
    \bigl(1 + o(1)\bigr) \qquad (\lambda \to \infty),$$
  while $(1 - q_n)^{n-1}(2 - q_n) > 1$ for every $n \ge 3$ (Remark 2.6, with limit
  $2 e^{-e/4} \approx 1.013 > 1$). Consequently, for every $n \ge 3$ and every bounded nonempty
  open set $\Omega \subseteq \mathbb{R}^n$, the sharp Theorem 2.4 upper bound is strictly larger
  than the literal right-hand side of Eq. (1.13) with $\frac{5n(n+2)}{96}$ for all sufficiently
  large $\lambda$.
- **Counterexample & non-vacuity theorems (proved under standard Lean axioms)**:
  - Exact evaluation $\frac{1}{48} J_1^3$ and refutation of $\frac{5}{48} J_1^3$ for all $J_1 > 0$:
    `Papers.arxiv_2507_20330.integral_sub_sqrt_mul_eq_one_div_48` and
    `Papers.arxiv_2507_20330.counterexample_line962_integral_five_div_48`
    (`ImprovedBerezinLiYauSharp.lean`).
  - Asymptotic refutation comparing the sharp Theorem 2.4 bound against the literal $5n(n+2)/96$
    expression for every $n \ge 3$ and every bounded nonempty open $\Omega \subseteq \mathbb{R}^n$:
    `Papers.arxiv_2507_20330.counterexample_dirichlet1_not_le_dirichlet2_paper_const`
    (`ImprovedBerezinLiYauSharp.lean`).
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2507_20330.exists_bounded_nonempty_open_domain`
    (`SpectralPreliminaries.lean`).
- **Adjusted formulation and downstream results**:
  - Replacing $\frac{5n(n+2)}{96}$ by $\frac{n(n+2)}{96}$ for $n \ge 3$ while keeping the planar
    value $C_1(2) = \frac{157}{480}$ unchanged defines
    `Papers.arxiv_2507_20330.repairedDirichletImprovementConst` (`Defs.lean`).
  - With `repairedDirichletImprovementConst`, Theorem 1.1
    (`Papers.arxiv_2507_20330.improved_berezin_li_yau`) and the explicit interval estimate of
    Theorem 2.8 (`Papers.arxiv_2507_20330.exists_polya_eigenvalue_in_interval_dirichlet`) hold in
    full generality for all $n \ge 2$.
  - The planar case $n = 2$ (`Papers.arxiv_2507_20330.improved_berezin_li_yau_dim_two`, where
    $C_1(2) = \frac{157}{480}$ matches `dirichletImprovementConst 2`), Theorem 2.4
    (`improved_berezin_li_yau_sharp`), Remark 2.5 (`improved_berezin_li_yau_strict_lt_classical`),
    Remark 2.6 (`dirichletGammaFactor_gt_one`, `tendsto_dirichletGammaFactor_atTop`), Corollary 2.7
    (`dirichlet_eigenvalue_lower_bound_improved`, `dirichlet_eigenvalue_dim_two_melas_improved`),
    Corollary 1.2 (`infinitely_many_dirichlet_polya`), and all Neumann results in Section 3 hold
    verbatim as stated in `arXiv:2507.20330v2`.

## Source & Attribution

- **Title**: *Improved Berezin-Li-Yau inequality and Kröger inequality and consequences*
- **Author(s)**: Zaihui Gan, Renjin Jiang, Fanghua Lin
- **Copyright**: Copyright © 2025 Zaihui Gan, Renjin Jiang, Fanghua Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20330 (`arXiv:2507.20330v2`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Architecture

All declarations reside in `namespace Papers.arxiv_2507_20330` across the following modules:

1. `Defs.lean`: Unit-ball volume `unitBallVolume`, moment of inertia `momentOfInertia`, inertia
   ratio `inertiaRatioJ1`, paper and amended constants `dirichletImprovementConst` and
   `repairedDirichletImprovementConst`, Dirichlet Riesz mean `dirichletRieszMean`, unitary Euclidean
   Fourier transform `unitaryFourier`, and Schwarz profile `radialRearrangementProfile`.
2. `GeometryAndSpectral.lean`: Center-of-mass and Euclidean ball moment-of-inertia formulas,
   symmetrization lower bound $I(\Omega) \ge \frac{n}{n+2} R_\Omega^2 |\Omega|$, unitary Plancherel
   identity, and gradient Fourier identity for $W^{1,2}_0(\Omega)$.
3. `SymmetrizationAndCalculus.lean`: Schwarz rearrangement Lipschitz regularity, radial integration
   by parts (`Lemma 2.2`), and the bathtub shift extremal (`Lemma 2.3`).
4. `SpectralPreliminaries.lean`: Sharp Jung diameter repair for Eq. (1.12) and three-ball
   counterexample (`n \ge 2`), together with the Faber–Krahn lower bound on $\lambda_1(\Omega)$.
5. `SpectralFourierDensity.lean`: Full non-compact-support `Lemma 2.1` ($W^{1,p}(\mathbb{R}^n)$ for
   all $1 \le p \le \infty$) and properties of the Dirichlet spectral Fourier density $F_\lambda$.
6. `ImprovedBerezinLiYauSharp.lean`: Sharp implicit-shift Riesz-mean bound (`Theorem 2.4`), strict
   improvement over classical Berezin–Li–Yau (`Remark 2.5`), Stirling/Gamma asymptotic estimates
   (`Remark 2.6`), and the line-962 / Eq. (1.14) prefactor counterexamples.
7. `ImprovedBerezinLiYau.lean`: Explicit planar quartic bound (`Eq. (2.12)`), explicit improved
   Berezin–Li–Yau inequality (`Theorem 1.1`), Melas-type eigenvalue lower bounds (`Corollary 2.7`),
   explicit Pólya eigenvalue intervals (`Theorem 2.8`), and infinitude of Pólya Dirichlet
   eigenvalues for $n \ge 3$ (`Corollary 1.2`).
8. `ImprovedKroger.lean`: Zero-extension $L^2(\Omega)$ and eigenvalue-weighted $H^1(\Omega)$
   Parseval identities, pointwise spectral lower bound (`Eq. (3.1)`), root-density Lipschitz
   estimate, and the quantitative improved Kröger inequality (`Theorem 1.3`).
9. `NeumannPolya.lean`: Classical Laptev (`Eq. (1.8)`) and Kröger (`Eq. (1.6)`) bounds, explicit
   Neumann Pólya intervals (`Theorem 3.1`), infinitude of Pólya Neumann eigenvalues for $n \ge 5$
   (`Corollary 1.4`), and Rellich–Kondrachov compactness witnesses on Euclidean balls.

## Source-to-Lean Correspondence (`BLYK_2025_.tex`, `arXiv:2507.20330v2`)

| Source item (`BLYK_2025_.tex`) | Lean declaration(s) in `Papers.arxiv_2507_20330` | Module |
|:--- |:--- |:--- |
| Moment of inertia $I(\Omega)$ & ratio $J_1(\Omega)$ (lines 274–285) | `momentOfInertia`, `inertiaRatioJ1`, `inertiaRatioJ1_sq` | `Defs.lean` |
| Eq. (1.12) (lines 283–288, 445) | `momentOfInertia_le_jung_diam_sq`, `inertiaRatioJ1_ge_jung_diam`, `exists_counterexample_momentOfInertia_quarter_diam_sq` | `SpectralPreliminaries.lean` |
| Constant $C_1(n)$, Eq. (1.14) (lines 301–306) | `dirichletImprovementConst`, `repairedDirichletImprovementConst` | `Defs.lean` |
| Theorem 1.1, Eq. (1.13) (lines 293–307) | `improved_berezin_li_yau`, `improved_berezin_li_yau_dim_two` | `ImprovedBerezinLiYau.lean` |
| Corollary 1.2 (lines 327–332) | `infinitely_many_dirichlet_polya` | `ImprovedBerezinLiYau.lean` |
| Theorem 1.3, Eq. (1.17) (lines 357–364, 1154–1248) | `improved_kroger_riesz_mean` | `ImprovedKroger.lean` |
| Corollary 1.4 (lines 366–373, 1294–1296) | `infinitely_many_neumann_polya`, `infinitely_many_neumann_polya_eigenvalue` | `NeumannPolya.lean` |
| Eqs. (1.12), (2.4), (2.8) (lines 286–288, 448–450, 694–696) | `momentOfInertia_ge_ball`, `inertiaRatioJ1_le_ball` | `GeometryAndSpectral.lean` |
| Lemma 2.1 (lines 465–515) | `schwarzSymmetrization_memLp_and_grad_eLpNorm_le_of_tendsto_zero`, `dirichletSpectralFourierDensity_symmetrization_memLp_and_grad_le`, `exists_dirichletSpectralFourierDensity_lemma_2_1` | `SpectralFourierDensity.lean` |
| Lemma 2.2 (lines 518–580) | `radial_integration_by_parts_bound` | `SymmetrizationAndCalculus.lean` |
| Lemma 2.3 (lines 583–654) | `exists_unique_bathtub_shift`, `bathtub_integral_le` | `SymmetrizationAndCalculus.lean` |
| Eqs. (2.5), (2.7), (2.9)–(2.10) (lines 430, 452–454, 674–707) | `dirichletVariationalEigenvalue_one_ge_weyl`, `four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt`, `dirichletSpectralFourierDensity_le`, `norm_gradient_dirichletSpectralFourierDensity_le`, `integral_sub_norm_sq_mul_dirichletSpectralFourierDensity` | `SpectralPreliminaries.lean`, `SpectralFourierDensity.lean` |
| Theorem 2.4 (lines 658–722) | `improved_berezin_li_yau_sharp` | `ImprovedBerezinLiYauSharp.lean` |
| Remark 2.5 & Eq. (1.7) (lines 253, 723–742) | `improved_berezin_li_yau_strict_lt_classical`, `classical_berezin_li_yau` | `ImprovedBerezinLiYauSharp.lean` |
| Eq. (2.12) (lines 799–802) | `improved_berezin_li_yau_dim_two_quartic` | `ImprovedBerezinLiYau.lean` |
| Line-962 integral & prefactor counterexamples (lines 960–962) | `integral_sub_sqrt_mul_eq_one_div_48`, `counterexample_line962_integral_five_div_48`, `counterexample_dirichlet1_not_le_dirichlet2_paper_const` | `ImprovedBerezinLiYauSharp.lean` |
| Remark 2.6 (lines 994–1004) | `dirichletGammaFactor_gt_one`, `tendsto_dirichletGammaFactor_atTop` | `ImprovedBerezinLiYauSharp.lean` |
| Corollary 2.7 (lines 1008–1014) | `dirichlet_eigenvalue_lower_bound_improved`, `dirichlet_eigenvalue_counting_improvement_repaired`, `dirichlet_eigenvalue_dim_two_melas_improved` | `ImprovedBerezinLiYau.lean` |
| Theorem 2.8 (lines 1024–1072) | `exists_polya_eigenvalue_in_interval_dirichlet` | `ImprovedBerezinLiYau.lean` |
| Section 3 Parseval & Eq. (3.1) (lines 1138–1152) | `neumann_fourier_l2_parseval`, `neumann_fourier_eigenvalue_parseval`, `neumann_fourier_riesz_lower_bound` | `ImprovedKroger.lean` |
| Eq. (1.8) & Eq. (1.6) (lines 244, 257) | `laptev_kroger_riesz_mean`, `kroger_eigenvalue_upper_bound` | `NeumannPolya.lean` |
| Theorem 3.1 (lines 1250–1293) | `exists_polya_eigenvalue_in_interval_neumann` | `NeumannPolya.lean` |
| Non-vacuity & Euclidean ball Rellich–Kondrachov witnesses | `exists_bounded_nonempty_open_domain`, `isCompactOperator_w1pValueL_ball`, `exists_bounded_open_neumann_polya_witness` | `SpectralPreliminaries.lean`, `NeumannPolya.lean` |
