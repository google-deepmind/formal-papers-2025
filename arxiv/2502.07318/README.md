# Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xavier Mestre and Adrian Agustin, *"Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime"* (`arXiv:2502.07318v1`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled source `main.tex` (`arXiv:2502.07318v1`) during Lean 4 formalization, together with the repaired Lean statements and compiling counterexample theorems in `namespace Papers.arxiv_2502_07318`.

---

### 1. Omitted $\frac{1}{2}$ Factor in Displayed Channel Hessian, Eq. (5)

- **Source location**: `arXiv:2502.07318v1`, Section II (Proposition 1, Eq. (5)), Appendix A, and Appendix C.
- **Note**: Appendix A defines $[\mathcal{H}_m(\mathbf{\Delta}_r)]_{i,j} = \frac{1}{2}\mathbf{\Delta}_r^T \left[\frac{d^2[\mathbf{H}_m(\mathbf{r})]_{i,j}}{d\mathbf{r}\,d\mathbf{r}^T}\right]_{\mathbf{r}=\mathbf{r}_0} \mathbf{\Delta}_r$, and Appendix C uses the halved quadratic term. However, the displayed formula Eq. (5) in Proposition 1 (and the specialization in Appendix A) omits the leading factor $\frac{1}{2}$, evaluating instead to the unhalved second directional derivative.
- **Lean repair & compiling counterexample**:
  - `channelHessian` (`ChannelDerivatives.lean`) includes the factor $\frac{1}{2}$ and satisfies `channel_taylor_expansion` (`TaylorExpansion.lean`).
  - `channelHessianUnhalved` (`ChannelDerivatives.lean`) records the unhalved printed expression, and `exists_channelHessianUnhalved_taylor_counterexample` (`TaylorExpansion.lean`) proves for $\xi = 1$, $\lambda = 1$, $\mathbf{p} = \mathbf{0}$, $\mathbf{r}_0 = (0, 0, 1)$, and $\mathbf{r}(s) = (s, 0, 1)$ ($s \to 0^+$) that the unhalved remainder violates $K\|\mathbf{r} - \mathbf{r}_0\|^3$ for every constant $K \in \mathbb{R}$.

---

### 2. Receiver-Height Dependence of the Cubic Error Constant in Corollary 1

- **Source location**: `arXiv:2502.07318v1`, Section II (Corollary 1) and Appendix B.
- **Note**: Corollary 1 states $|\epsilon_M| \le K\|\mathbf{\Delta}_r\|^3$ for a "nice constant $K$" — defined in Remark 1 as depending only on $|\xi|, \bar{P}, \sigma^2, \lambda$ and independent of $\mathbf{r}_0, \mathbf{r}$. In Appendix B, the proof bounds the polynomial expressions at $\|\mathbf{r}_{m,0}\|^{-1} < z_0^{-1}$ and $\|\mathbf{\bar{r}}_{m,0}\|^{-1} < (\min\{z, z_0\})^{-1}$, which grow unboundedly as $\min\{z_0, z\} \to 0^+$. Thus a bound holds uniformly on any fixed half-space $z_0, z \ge z_{\min} > 0$, but not with a single global constant $K$ over all $z_0, z > 0$.
- **Lean repair & compiling counterexample**:
  - `exists_nicePolynomial_snrTaylorError_bound` (`FiniteQuadric.lean`) proves $|\epsilon_M| \le \mathrm{Q}(z_{\min}^{-1})\|\mathbf{r} - \mathbf{r}_0\|^3$ uniformly in $M$, $\Delta_T$, $\|\mathbf{w}\| \le 1$, and $z_0, z \ge z_{\min} > 0$ for a nice polynomial $\mathrm{Q}$, and `exists_nicePolynomial_yzPlane_limsup_snrTaylorError_bound` (`HolographicConvergence.lean`) lifts this bound to $\limsup_{M \to \infty} |\epsilon_M|$.
  - `exists_snrTaylorError_not_uniform_in_z0` (`FiniteQuadric.lean`) proves for $M = 0$, $\Delta_T = 1$, $\lambda = 1$, $\xi = 1$, $\bar{P} = \sigma^2 = 1$, $t_{\mathrm{pol}} = 1$, $\mathbf{r}_0 = (0, 0, z_0)$, and $\mathbf{r} = (z_0, 0, z_0)$ that $|\epsilon_0| = \frac{5}{4 z_0^2}$ while $\|\mathbf{r} - \mathbf{r}_0\|^3 = z_0^3$, exceeding $K\|\mathbf{r} - \mathbf{r}_0\|^3$ for any global $K$ as $z_0 \to 0^+$.

---

### 3. Transposed $\varrho$-Regime Labels and Missing Factor of $4$ in Section III-A Asymptotics

- **Source location**: `arXiv:2502.07318v1`, Section III-A (Eq. (23) and $D_{\min}$).
- **Note**: Two discrepancies occur in the asymptotic expansions of the broadside feasibility threshold $\tau(\varrho)$ (the left-hand side of Eq. (23)):
  1. **Swapped regime labels**: The text introduces $\frac{3\sqrt{15}}{2\pi \varrho} + o(1)$ as holding "for large values of $\varrho$" and the linear asymptote as holding "for small values of $\varrho$". In fact, $\frac{3\sqrt{15}}{2\pi \varrho}$ is the small-$\varrho$ ($\varrho \to 0^+$, large $D/L$) asymptote — matching $D_{\max}$ and Fig. 4 — whereas the linear asymptote describes $\varrho \to +\infty$ (small $D/L$, matching $D_{\min}$ and Fig. 4).
  2. **Missing factor of $4$ in the large-$\varrho$ constant offset**: Expanding $\tau(\varrho)^2$ as $\varrho \to +\infty$ gives
     $$\tau(\varrho) = \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}\left(\varrho + \frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right) + o(1),$$
     whose constant offset $\frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}$ is $4$ times the printed value $\frac{\pi^2 + 20}{14\pi(\pi^2 - 8)}$ in Section III-A (both in the threshold expansion and in $D_{\min}$).
- **Lean repairs & compiling counterexamples** (`BroadsideAsymptotics.lean`):
  - `tendsto_broadsideThreshold_sub_small_rho` proves $\tau(\varrho) - \frac{3\sqrt{15}}{2\pi\varrho} \to 0$ as $\varrho \to 0^+$.
  - `tendsto_broadsideThreshold_sub_large_rho` proves $\tau(\varrho) - \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}\left(\varrho + \frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right) \to 0$ as $\varrho \to +\infty$, paired with the repaired `broadsideMinDistApprox`.
  - `not_tendsto_broadsideThreshold_paper_swapped_regimes` proves that neither transposed difference converges to $0$ in its stated regime.
  - `tendsto_broadsideThreshold_sub_paper_unrepaired_const` and `tendsto_broadsideThreshold_sub_paper_unrepaired_const_ne_zero` prove that using the printed constant $\frac{\pi^2 + 20}{14\pi(\pi^2 - 8)}$ leaves a strictly positive residual $\frac{3}{56}\sqrt{\frac{7}{\pi^2 - 8}}\frac{\pi^2 + 20}{\pi(\pi^2 - 8)} > 0$ as $\varrho \to +\infty$.

---

### 4. Printed High-Distance Expansion of $D^2 \gamma_1$ in Section III-B

- **Source location**: `arXiv:2502.07318v1`, Section III-B (Eq. (21) and Eq. (24)).
- **Note**: Section III-B displays
  $$D^2 \gamma_1 = \frac{(5\cos^2\theta - 1)(\cos^2\theta + 1)}{4\cos^6\theta} + \frac{(2\cos^2\theta - 1)(4\cos^4\theta - 3\cos^2\theta - 3)}{6\cos^8\theta}\varrho^2 + O(\varrho^4).$$
  Direct substitution of the $O(\varrho^4)$ expansions of $D^2\chi_2$, $D^4\chi_4$, and $D^3\bar{\chi}_3$ into Eq. (21) ($\gamma_1 = (3\chi_2\chi_4 - \bar{\chi}_3^2 - z_0^2\chi_4^2)/\chi_2^2$, $z_0 = D\cos\theta$) instead gives
  $$D^2\gamma_1 = 2 + \left(5 - \frac{16}{3}\cos^2\theta\right)\varrho^2 + O(\varrho^4)$$
  for all $\theta \in (-\pi/2, \pi/2)$. At $\theta = 0$ both formulas give $2 - \frac{1}{3}\varrho^2$, whereas for $\theta \neq 0$ the printed leading term diverges from $2$ (for instance, at $\theta = \pi/3$ it equals $5$, and for $\cos^2\theta < 1/5$ it is negative despite $\gamma_1 > 0$).
  *(Minor typographical note in Eq. (24): the $(1,1)$ entry prints `\left(` before `61 - 74 c_\theta^2\left(` instead of a closing parenthesis `)`.)*
- **Lean repair & compiling counterexamples** (`HighDistanceAsymptotics.lean`):
  - `dimlessGamma1_expansion` (and `holoTransverseCurvature_highDist_expansion`) proves the exact expansion $2 + \left(5 - \frac{16}{3}\cos^2\theta\right)\varrho^2 + O(\varrho^4)$ as $\varrho \to 0^+$.
  - `paperPrintedGamma1Approx`, `not_tendsto_dimlessGamma1_paper_formula`, and `not_isBigO_dimlessGamma1_paper_formula` prove at $\theta = \pi/3$ that the difference between $D^2\gamma_1$ and the printed expression does not converge to $0$ (and hence is not $O(\varrho^4)$).

---

### 5. Total Aperture Label $2L = 25\lambda$ vs $L = M\Delta_T = 25\lambda$ in Section IV

- **Source location**: `arXiv:2502.07318v1`, Section IV.
- **Note**: Section IV specifies $\Delta_T = \lambda/2$ and $2M + 1 = 101$ antennas ($M = 50$), and writes "so that the total dimension of the array was $2L = 25\lambda$". Under the paper's definition $M\Delta_T \to L$ (Section III, with total aperture $2L$), $M = 50$ and $\Delta_T = \lambda/2$ give one-sided half-length $L = M\Delta_T = 25\lambda$ and total aperture $2L = 50\lambda$. Consistently, broadside points such as $z_0 = 20\,\mathrm{m}$ plotted inside the feasibility region in Section IV require $L = 25\lambda$ ($2L = 50\lambda$), since a total aperture of $2L = 25\lambda$ ($L = 12.5\lambda$) renders $z_0 = 20\,\mathrm{m}$ broadside infeasible.
- **Lean verification & counterexample** (`BroadsideAsymptotics.lean`):
  - `benchmarkULA_aperture_identities` records `benchmarkULA.halfLength = 25 * benchmarkULA.wavelength` ($2L = 50\lambda \neq 25\lambda$).
  - `benchmarkULA_broadside_posDef_ten` and `benchmarkULA_broadside_posDef_twenty` prove broadside holographic feasibility for `benchmarkULA` ($L = 25\lambda$) at $z_0 = 10\,\mathrm{m}$ and $z_0 = 20\,\mathrm{m}$, and `benchmarkULA_broadside_not_posDef_fortyFive` proves infeasibility at $z_0 = 45\,\mathrm{m}$.
  - `not_holoQuadricMatrix_broadside_posDef_half_aperture_twenty` proves broadside infeasibility at $z_0 = 20\,\mathrm{m}$ under the half-sized total aperture $2L = 25\lambda$ ($L = 12.5\lambda$).

## Source & Attribution

- **Title**: *Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime*
- **Author(s)**: Xavier Mestre, Adrian Agustin
- **Copyright**: Copyright © 2025 Xavier Mestre, Adrian Agustin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07318 (`arXiv:2502.07318v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2502_07318` and are formally verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero extra axioms, and zero conditional conjecture assumptions.

The formalization covers every analytical construction, remark, lemma, proposition, corollary, asymptotic expansion, and benchmark calculation from the compiled source `main.tex` (`arXiv:2502.07318v1`):

- **Section II & Appendices A–C**: Discrete ULA dyadic Green's channel model (`UniformLinearArray`, `elementChannel`, `polChannel`), received SNR and optimal matched spatial filter (`receivedSNR`), nice constants and nice polynomials (`IsNicePolynomial`, Remark 1), first three directional derivatives (Lemma 1), second-order elementwise channel Taylor expansion (Proposition 1), second-order SNR perturbation and uniform half-space cubic remainder bound (Corollary 1), and the finite-$M$ $yz$-plane quadric expansion and ellipsoid geometry/volume (Proposition 2).
- **Section III**: Continuous-aperture holographic moments $\chi_k, \bar{\chi}_k$ and interval integral representations, holographic quadric parameters $(\mathfrak{m}, \mathcal{M})$ and $\gamma_1 > 0$, ellipsoid geometry and Lebesgue volume, dimensionless scaling invariance in $(\varrho, \theta, L/\lambda)$ (Remark 2), and Riemann-sum convergence from the discrete ULA to the holographic regime ($M \to \infty$, $M\Delta_T(M) \to L$) for moments, quadric parameters, ordered eigenvalues, semi-axes, ellipsoid center, volume, and uniform $\limsup$ cubic error bounds.
- **Section III-A**: Broadside ($y_0 = 0$) feasibility equivalence $\mathcal{M} \succ 0 \iff \tau(\varrho) < L/\lambda$, global minimum bound $\tau(\varrho) > 2.20479$ and upper bound $\tau(1.72776) < 2.20480$ yielding the minimum broadside aperture $2L > 4.4\lambda$ and feasibility existence for $L \ge 2.20480\lambda$, small-$\varrho$ Fraunhofer asymptotics ($D_{\max} = \frac{\pi}{12\sqrt{15}} D_{\mathrm{Fraun}}$), and repaired large-$\varrho$ linear asymptotics and minimum distance $D_{\min}$.
- **Section III-B**: Small-$\varrho$ ($D/L \to \infty$) $O(\varrho^4)$ and $O(\varrho^6)$ expansions for the dimensionless moments $D^k \chi_k, D^k \bar{\chi}_k$, repaired transverse curvature $D^2 \gamma_1$, $2\times 2$ plane matrix $D^2 \mathcal{M}_2$, ordered eigenvalues $D^2 \gamma_2, D^2 \gamma_3$, high-distance feasibility region inequality, drift $D\mathfrak{m}_2$, and ellipsoid parameter $\mu$, plus physical $D \to \infty$ corollaries.
- **Section IV**: Formalized `benchmarkULA` array configuration ($M = 50$, $\Delta_T = 0.05\,\mathrm{m}$, $\lambda = 0.1\,\mathrm{m}$, $L = 2.5\,\mathrm{m} = 25\lambda$, $2L = 50\lambda$) together with broadside feasibility/infeasibility theorems at $z_0 = 10\,\mathrm{m}$, $z_0 = 20\,\mathrm{m}$, and $z_0 = 45\,\mathrm{m}$. Illustrative numerical contour and curve plots (Figs. 2–10) are simulation figures outside the formal theorem inventory.

Five statement discrepancies identified in `arXiv:2502.07318v1` are amended in the main theorems and paired with compiling counterexamples in `## Formalization Notes`: (1) the omitted $\frac{1}{2}$ factor in the displayed Hessian formula Eq. (5), (2) the $\min\{z_0, z\}^{-1}$ dependence of the cubic SNR error constant in Corollary 1, (3) the transposed small-/large-$\varrho$ prose labels and missing factor of $4$ in the large-$\varrho$ constant offset in Section III-A, (4) the printed $D^2\gamma_1$ expansion in Section III-B, and (5) the total-aperture label $2L = 25\lambda$ vs $L = M\Delta_T = 25\lambda$ ($2L = 50\lambda$) in Section IV.

## Module Map

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv-2502.07318.lean`](Papers/arxiv_2502_07318/) | — | Umbrella module re-exporting all 10 submodules |
| [`ChannelModel.lean`](Papers/arxiv_2502_07318/ChannelModel.lean) | 850 | ULA setup (`benchmarkULA`), Green's channel, `receivedSNR`, moments, `IsNicePolynomial`, Lemma 1 derivatives |
| [`ChannelDerivatives.lean`](Papers/arxiv_2502_07318/ChannelDerivatives.lean) | 960 | `channelGradient`, `channelHessian`, `channelHessianUnhalved`, 1st–3rd directional derivatives |
| [`TaylorExpansion.lean`](Papers/arxiv_2502_07318/TaylorExpansion.lean) | 1,037 | Elementwise operator-norm bounds, Proposition 1 (`channel_taylor_expansion`), unhalved-Hessian counterexample |
| [`FiniteQuadric.lean`](Papers/arxiv_2502_07318/FiniteQuadric.lean) | 1,397 | Polarized Taylor operators, Corollary 1, half-space error bound, $z_0$-uniformity counterexample, Proposition 2 |
| [`HolographicMoments.lean`](Papers/arxiv_2502_07318/HolographicMoments.lean) | 1,453 | Continuous-aperture moments & integrals, holographic quadric, $\gamma_1 > 0$, Remark 2 dimensionless scaling |
| [`EllipsoidGeometry.lean`](Papers/arxiv_2502_07318/EllipsoidGeometry.lean) | 651 | Finite-$M$ & holographic ellipsoid center, $yz$-symmetry, Schur formula for $\mu$, and Lebesgue volume |
| [`BroadsideFeasibility.lean`](Papers/arxiv_2502_07318/BroadsideFeasibility.lean) | 1,387 | Broadside threshold $\tau(\varrho)$, $\tau(\varrho) > 2.20479$, $\tau(1.72776) < 2.20480$, minimum aperture $2L > 4.4\lambda$ |
| [`BroadsideAsymptotics.lean`](Papers/arxiv_2502_07318/BroadsideAsymptotics.lean) | 1,204 | Small-/large-$\varrho$ asymptotics of $\tau(\varrho)$, Fraunhofer/$D_{\min}$ formulas, Section III-A formalization notes & Section IV witnesses |
| [`HighDistanceAsymptotics.lean`](Papers/arxiv_2502_07318/HighDistanceAsymptotics.lean) | 1,489 | High-$D/L$ $O(\varrho^4)$ expansions, repaired $D^2\gamma_1$ + counterexample, $D^2\mathcal{M}_2$, eigenvalues, $D\mathfrak{m}_2$, $\mu$ |
| [`HolographicConvergence.lean`](Papers/arxiv_2502_07318/HolographicConvergence.lean) | 1,117 | Riemann-sum convergence $s_M^{(k)} \to \chi_k$, quadric/SNR/eigenvalue/volume convergence, uniform $\limsup$ bounds |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Key Lean Declarations (`Papers.arxiv_2502_07318`) |
|:--- |:--- |
| Sec. II (Eqs. (1), (2), (3)) | `UniformLinearArray`, `ulaElementPos`, `greenScalar`, `radialProjector`, `perpProjector`, `elementChannel`, `polSelector`, `polChannel`, `receivedSNR`, `receivedSNR_at_target` |
| Remark 1 | `IsNicePolynomial`, `eval_nonneg_of_isNicePolynomial`, `eval_mono_of_isNicePolynomial` |
| Lemma 1 (App. A) | `hasDerivAt_norm_sub_line`, `hasDerivAt_inv_sq_smul_sub_line`, `hasDerivAt_perpProjector_line`, `hasDerivAt_greenScalar_line`, `hasDerivAt_elementChannel_line`, `hasDerivAt_channelGradient_line`, `hasDerivAt_channelSecondDeriv_line` |
| Proposition 1 (App. A) | `channelGradient`, `channelHessian`, `channelRemainder`, `channel_taylor_expansion`, `channel_taylor_expansion_zMin`, `exists_channelHessianUnhalved_taylor_counterexample` |
| Corollary 1 (App. B) | `polGradient`, `polHessian`, `polRemainder`, `polChannel_eq_taylor_add_remainder`, `receivedSNR_eq_taylor_add_error`, `receivedSNR_eq_star_add_error`, `exists_nicePolynomial_snrTaylorError_bound`, `exists_snrTaylorError_not_uniform_in_z0` |
| Proposition 2 (App. C) | `arrayInvDistSum`, `arraySignedOffsetSum`, `finiteQuadricDrift`, `finiteTransverseCurvature_pos`, `finiteQuadricPlaneMatrix`, `finiteQuadricMatrix`, `yzPlane_gram_eigvec`, `yzPlane_quadric_matrix_identity`, `yzPlane_quadric_filter_identity`, `yzPlane_quadric_identity` |
| Sec. II–III Ellipsoids (Eqs. (18)–(19)) | `finiteEllipsoidMu_pos`, `finiteEllipsoidMu_eq_schur`, `finiteEllipsoidCenter`, `quadricSublevelSet_symm_x`, `volume_quadricSublevelSet`, `holoEllipsoidMu_pos`, `holoEllipsoidMu_eq_schur`, `holoEllipsoidCenter`, `holoQuadricSublevelSet_symm_x`, `volume_holoQuadricSublevelSet` |
| Sec. III Holographic Limit | `holoSignedOffset_eq_integral`, `holoInvDist{2,3,4,6}_eq_integral`, `holoTransverseCurvature_pos`, `tendsto_arraySignedOffsetSum`, `tendsto_arrayInvDistSum_{two,three,four,six}`, `tendsto_finiteQuadricMatrix`, `tendsto_finiteQuadricPlaneMatrix_{max,min}Eigenvalue`, `eventually_finiteQuadricMatrix_posDef`, `tendsto_finiteEllipsoidVolume`, `exists_nicePolynomial_yzPlane_limsup_snrTaylorError_bound` |
| Remark 2 | `dimlessChiBar_eq`, `dimlessChi{2,3,4,6}_eq`, `dimlessGamma1_eq`, `dimlessDrift2_eq`, `dimlessPlaneMatrix_eq`, `dimlessEllipsoidMu_eq`, `dimlessEllipsoidSemiAxis_eq`, `dimlessEllipsoidVolume_eq` |
| Sec. III-A Broadside (Eq. (23), $D_{\max}$, $D_{\min}$) | `broadsideThreshold`, `holoQuadricMatrix_broadside_posDef_iff_threshold_lt`, `broadsideThreshold_gt`, `broadsideThreshold_at_min_lt`, `broadside_min_aperture_length`, `holoQuadricMatrix_broadside_min_aperture`, `broadside_feasible_exists_of_aperture_ge`, `tendsto_broadsideThreshold_sub_small_rho`, `fraunhoferDistance`, `broadsideMaxDistApprox_eq_fraunhofer`, `tendsto_broadsideThreshold_sub_large_rho`, `broadsideMinDistApprox`, `not_tendsto_broadsideThreshold_paper_swapped_regimes`, `tendsto_broadsideThreshold_sub_paper_unrepaired_const_ne_zero` |
| Sec. III-B High-$D/L$ (Eqs. (24), (25)) | `dimlessChi{2,3,4,6}_expansion`, `dimlessChiBar{2,3,5}_expansion`, `dimlessGamma1_expansion`, `not_tendsto_dimlessGamma1_paper_formula`, `dimlessPlaneMatrix_expansion`, `dimlessPlaneMatrix_opNorm_expansion`, `dimlessPlane{Max,Min}Eigenvalue_expansion`, `highDist_feasibility_approx_iff`, `dimlessDrift2_expansion`, `dimlessEllipsoidMu_expansion`, `holo*_highDist_expansion` |
| Sec. IV Benchmark Witnesses | `benchmarkULA`, `benchmarkULA_aperture_identities`, `benchmarkULA_broadside_posDef_ten`, `benchmarkULA_broadside_posDef_twenty`, `not_holoQuadricMatrix_broadside_posDef_half_aperture_twenty`, `benchmarkULA_broadside_not_posDef_fortyFive` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2502_07318'
lake exe axioms --module 'Papers.arxiv_2502_07318'
```
