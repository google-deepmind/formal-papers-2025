# Formalization of `arXiv:2504.04331v2` (Övgün–Fathi, Lorentz Gauge Theory Black Holes)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Ali Övgün and Mohsen Fathi, *Shedding Light on Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory*, `arXiv:2504.04331v2` (resubmitted to NPB 30 July 2025), *Nuclear Physics B* **1018** (2025), 117063, DOI: `10.1016/j.nuclphysb.2025.117063`.

All definitions, lemmas, theorems, counterexamples, and amended statements are formalized in `namespace Papers.arxiv_2504_04331`, built on canonical `TauCeti` and `Mathlib` manifolds, Levi-Civita connections, curvature invariants, geodesic equations, measure-theoretic integrals, and asymptotic filters using **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s**, zero external axiomatized theorems, and zero paper-specific additions to `PaperLib/`.

## Formalization Notes

Full mathematical details, line-by-line citations to `main.tex`, and adjusted formulations appear in [Formalization Notes](#formalization-notes):

1. **Formalization notes 1a–1b** (`erratum1_scalarCurvature_counterexample`, `erratum_sec2_trialRescaling_counterexample`, `main.tex:311–329`): 4D Ricci scalar is $2(1 - 1/A_0^2)/r^2$, not $2(1 - A_0^2)/r^2$; the trial rescaling $(t,r) = (A_0\tilde t, A_0\tilde r)$, $m_S = A_0\tilde m_S$ yields $-(1 - A_0^2\tilde m_S/(4\pi m_P^2\tilde r))\,d\tilde t^2 + A_0^4(1 - A_0^2\tilde m_S/(4\pi m_P^2\tilde r))^{-1}d\tilde r^2 + A_0^2\tilde r^2\,d\Omega^2$, unlike the printed $(t,r)$-sector in `main.tex:319`.
2. **Formalization notes 2a–2d** (`erratum2a_circle_limits_counterexample`, `lgt_corrected_gaussBonnet_deflection_iff`, `erratum2c_u₀_paper_counterexample`, `erratum2c_deflection_mismatch`, `erratum_solarLimb_coeff_counterexample`, `main.tex:451–585`): large-$R$ optical circle limits scale with $A_0$; Gauss–Bonnet and null-orbital amplitude repairs give $\pi(A_0 - 1) + 4 A_0^4 M/b$; solar-limb $\delta_{\mathrm{GR}}^2$ coefficient is $3\pi A_0^3/64$, not $3\pi A_0^3/16$.
3. **Formalization notes 3a–3b** (`erratum3_shadowObserver_counterexample`, `erratum_sec5_eht_constraints_counterexample`, `main.tex:631, 656–661`): asymptotic static-observer observable is $r_{\mathrm{sh}}/A_0$, not $r_{\mathrm{sh}}$; Sec. 5 $1\sigma$ EHT bounds force $A_0 \in (0.994, 1.043)$ for M87* (not $[0.96, 1.12]$) and $A_0 \in (0.918, 1.012)$ for Sgr A* (not $[0.84, 1.12]$).
4. **Formalization notes 4a–4d** (`erratum4a_paper_coefficients_counterexample`, `erratum4b_kbar_arg_counterexample`, `erratum4c_IR_integrand_counterexample`, `erratum4d_rmag_counterexample`, `main.tex:712–782, 873`): `(1 - A)` Bozza factors and $C'^2$ in `eq:x12`, `eq:x2ph`; $r_{\mathrm{ph}}^2\mathfrak{L}'(r_{\mathrm{ph}}) = 6$ in `eq:kb_1`; $I_R$ integrand `eq:IR_0_integ` & `Fig. 4` cusp at $A_0 = 1/\sqrt{3}$; linear flux ratio vs. `2.5 log₁₀` magnitude scale in `eq:rmag_0`.

This document logs mathematical discrepancies encountered in the compiled LaTeX source of:

> Ali Övgün and Mohsen Fathi, *Shedding Light on Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory*, `arXiv:2504.04331v2` (*Nucl. Phys. B* **1018**, 117063 (2025)), `main.tex`.

Only compiled claims in `arXiv:2504.04331v2` that fail under all standing hypotheses of the paper are recorded here. Each entry cites exact `main.tex` line numbers, states the discrepancy collegially, provides a Lean-verified counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and documents the sharp amended statement proved in `Papers.arxiv_2504_04331`. Additionally, in Sec. 3 (`eq:NearHorizonAction`), `lgtRadialIntegrand_sub_pole_isBigO` proves an $O(1)$ remainder rather than the printed $O(r - r_H)$ remainder (because $1/f(r) - 1/(2\tilde\kappa(r - r_h)) = A_0^2$ introduces an $E A_0^2$ constant term), while still proving the vanishing integral limit `tendsto_lgtNearHorizonErrorIntegral_zero` as $\varepsilon \to 0$.

---

### Note 1: 4D Scalar Curvature and Sec. 2 Trial Coordinate Rescaling (`Sec. 2`)

### Formalization note 1a: 4D Scalar Curvature Sign/Reciprocal (`main.tex:329`)

- **Source statement (`main.tex:327–331`)**: For the 4D Lorentz Gauge Theory (LGT) line element
  $$ds^2 = -f(r)\,dt^2 + f(r)^{-1}\,dr^2 + r^2(d\theta^2 + \sin^2\theta\,d\varphi^2), \qquad f(r) = \frac{1}{A_0^2} - \frac{m_S}{4\pi m_P^2 r},$$
  `main.tex:329` writes $R = 2(1 - A_0^2)/r^2$.
- **Exact computation (`CurvatureAndHorizon.lean`)**: Because $f(\infty) = 1/A_0^2$ rather than $A_0^2$, computing the Ricci scalar from the Levi-Civita connection of `lgtMetric4D` yields
  $$R = \frac{2\left(1 - A_0^{-2}\right)}{r^2}$$
  (`lgtMetric4D_scalarCurvature`). Both expressions agree only at $A_0^2 = 1$, and both confirm that $R \neq 0$ whenever $A_0^2 \neq 1$ (so `lgtMetric4D_not_isLocalIsometry_schwMetric4D` remains valid for every Schwarzschild mass $M'$).
- **Counterexample**: `Papers.arxiv_2504_04331.erratum1_scalarCurvature_counterexample` (`CurvatureAndHorizon.lean`) evaluates $R$ at $A_0 = 2, m_S = 8\pi, m_P = 1, r = 2$, proving $R = 3/8 \neq -3/2 = 2(1 - 2^2)/2^2$.

### Formalization note 1b: Sec. 2 Trial Rescaling `(t̃, r̃) = (t/A₀, r/A₀)` Pullback (`main.tex:311–326`)

- **Source statement (`main.tex:311–319`)**: Applying the trial rescaling $\tilde t = t/A_0$, $\tilde r = r/A_0$, $\tilde m_S = m_S/A_0$ (`t = A₀ t̃`, `r = A₀ r̃`, `m_S = A₀ m̃_S`) to `eq:metr_1`, `main.tex:318–319` states that the $(t,r)$-sector becomes
  $$-d\tilde t^2 + \left(1 - \frac{\tilde m_S}{4\pi m_P^2 \tilde r}\right)^{-1} d\tilde r^2,$$
  while correctly concluding that the angular sector transforms as $r^2\,d\Omega^2 = A_0^2 \tilde r^2\,d\Omega^2 \neq \tilde r^2\,d\Omega^2$ unless $A_0^2 = 1$.
- **Exact computation & repair (`CurvatureAndHorizon.lean`, `Shadow.lean`)**:
  1. Substituting $(t, r) = (A_0 \tilde t, A_0 \tilde r)$ and $m_S = A_0 \tilde m_S$ directly into `lgtMetric4D` (`lgt_trialRescaling_pullback`) yields
     $$-\left(1 - \frac{A_0^2 \tilde m_S}{4\pi m_P^2 \tilde r}\right) d\tilde t^2 + A_0^4 \left(1 - \frac{A_0^2 \tilde m_S}{4\pi m_P^2 \tilde r}\right)^{-1} d\tilde r^2 + A_0^2 \tilde r^2\,d\Omega^2,$$
     so `main.tex:319` drops the lapse factor on $-d\tilde t^2$, omits the factor $A_0^2$ multiplying $\tilde m_S$, and omits $A_0^4$ on $d\tilde r^2$.
  2. The genuine $(t,r)$-sector rescaling to Schwarzschild is $(\tilde t, \tilde r) = (t/A_0, A_0 r)$ with $\tilde m_S = A_0^3 m_S$ (`lgtInducedMetric2D_rescaling_isLocalIsometry`), while no diagonal coordinate rescaling $(\alpha t, \beta r, \theta, \varphi)$ maps `lgtDiag4D` to `schwDiag4D M'` unless $\alpha^2 = \beta^2 = A_0^2 = 1$ (`lgtDiag4D_diagonal_rescaling_obstruction`, `lgt_eq18_rescaling_obstruction`).
- **Counterexample**: `Papers.arxiv_2504_04331.erratum_sec2_trialRescaling_counterexample` (`Shadow.lean`) computes the exact 4D `mfderiv` pullback at $A_0 = 2, \tilde m_S = 8\pi, m_P = 1, \tilde r = 10$, giving $-1/5 \neq -1$ for $d\tilde t^2$, $80 \neq 5/4$ for $d\tilde r^2$, and $400 \neq 100$ for $d\theta^2$.

---

### Note 2: Weak Lensing Asymptotics, Gauss–Bonnet Boundary, Orbital Amplitude, and PPN Coefficient (`Sec. 4`)

### Formalization note 2a: Large-$R$ Geodesic Curvature and Speed Limits (`main.tex:451–455`, Eqs. `eq:kappa_limit`, `eq:large_R_limit`)

- **Source statement (`main.tex:451–455`)**: For the circular boundary $C_R = \{r = R\}$ in the equatorial optical metric $d\sigma^2 = f(r)^{-2}\,dr^2 + r^2 f(r)^{-1}\,d\varphi^2$, `main.tex:451` states $\lim_{R\to\infty} \kappa(C_R) = 1/R$ (interpreted as $R\,\kappa(C_R) \to 1$) and `main.tex:455` writes $dt/d\varphi = R$ and $\kappa(C_R)\,dt = d\varphi$ as $R \to \infty$.
- **Exact computation (`WeakLensing.lean`)**: Since $f(R) \to 1/A_0^2$ as $R \to \infty$, the TauCeti unit-speed geodesic curvature `lgtCircleKappa` and arc-length speed `lgtCircleSpeed` satisfy
  $$R\,\kappa(C_R) \longrightarrow \frac{1}{A_0^2}, \qquad \frac{1}{R}\frac{dt}{d\varphi} \longrightarrow A_0, \qquad \kappa(C_R)\frac{dt}{d\varphi} \longrightarrow \frac{1}{A_0} \qquad (R \to \infty, \; A_0 > 0)$$
  (`tendsto_mul_lgtCircleKappa`, `tendsto_lgtCircleSpeed_div`, `tendsto_lgtCircleKappa_mul_speed`). The GR limit $(1, 1, 1)$ holds only when $A_0 = 1$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum2a_circle_limits_counterexample` (`WeakLensing.lean`) proves at $A_0 = 2, m_S = 8\pi, m_P = 1$ that none of the three limits equals $1$.

### Formalization note 2b: Gauss–Bonnet Boundary Term and Asymptotic Deficit Angle (`main.tex:456–474`, Eqs. `eq:deflection_integral`–`eq:compact_derived`)

- **Source statement (`main.tex:456–474`)**: Using the GR boundary limit $\kappa(C_R)\,dt/d\varphi \to 1$ and the unperturbed straight line $r = b/\sin\varphi$ over $\varphi \in [0,\pi]$, the paper obtains $\alpha \approx 4 A_0 M/b + 3\pi A_0^3 M^2/(4b^2)$.
- **Exact computation & repair (`WeakLensing.lean`)**:
  1. `paper_weakDeflection_truncated_integral_eq_mass` verifies that integrating only the $O(r^{-2})$ and $O(r^{-3})$ bulk terms over $r \in (b/\sin\varphi, \infty)$, $\varphi \in [0,\pi]$ produces the paper's formula $4 A_0 M/b + 3\pi A_0^3 M^2/(4b^2)$ algebraically.
  2. However, using the true asymptotic boundary rate $\kappa(C_R)\,dt/d\varphi \to 1/A_0$ together with the true leading-order trajectory $r_0(\varphi) = b/(A_0\sin(\varphi/A_0))$ over $\varphi \in [0, \pi A_0]$ (`lgt_corrected_gaussBonnet_bulk_integral`, `lgt_corrected_gaussBonnet_deflection_iff`) yields
     $$\alpha_{\mathrm{true}} = \pi(A_0 - 1) + \frac{4 A_0^4 M}{b}$$
     (reflecting the asymptotic solid/conical deficit since $f(\infty) = 1/A_0^2 \neq 1$).

### Formalization note 2c: Perturbative Null Orbital Amplitude (`Sec. 4.1`, `main.tex:549–585`)

- **Source statement (`main.tex:549–585`)**: Solving the second-order orbital ODE $u'' + u/A_0^2 = 3 M u^2$ with $u = 1/r$, the paper sets $u_0(\varphi) = (1/b)\sin(\varphi/A_0)$ (`u₀_paper`) and deduces $\alpha = 4 A_0 M/b$ (`main.tex:585`).
- **Exact computation & repair (`WeakLensing.lean`)**:
  1. While `u₀_paper` satisfies $u'' + u/A_0^2 = 0$, the exact first-order null orbital equation (`orbital_eq_firstOrder`) at $m_S = 0$ is $(u')^2 + u^2/A_0^2 = 1/b^2$, whose solution is `u₀_true` $u_0(\varphi) = (A_0/b)\sin(\varphi/A_0)$ (`u₀_true_solves_both`), whereas `u₀_paper` violates $(u')^2 + u^2/A_0^2 = 1/b^2$ whenever $A_0^2 \neq 1$ (`u₀_paper_harmonic_and_null_failure`).
  2. Solving $u = u_0 + \delta u$ with `u₀_true` (`δu_true_solves_ode`, `u_true_linearized_deflection`) recovers $\alpha_{\mathrm{true}} = \pi(A_0 - 1) + 4 A_0^4 M/b$, matching the repaired Gauss–Bonnet result (Formalization note 2b).
- **Verified counterexamples**: `Papers.arxiv_2504_04331.erratum2c_u₀_paper_counterexample` proves $(u_{0,\mathrm{paper}}'(0))^2 + u_{0,\mathrm{paper}}(0)^2/4 = 1/4 \neq 1$ at $A_0 = 2, b = 1$; `erratum2c_deflection_mismatch` proves $\pi(2 - 1) + 4 \cdot 2^4 M/b \neq 8 M/b$ for all $M, b > 0$.

### Formalization note 2d: Solar-Limb $\delta_{\mathrm{GR}}^2$ Coefficient Typo (`Sec. 4`, `main.tex:489`)

- **Source statement (`main.tex:489`)**: Substituting $\delta_{\mathrm{GR}} = 4 M_\odot / R_\odot$ into `eq:compact_derived` (`main.tex:474`), $\alpha = 4 A_0 M/b + 3\pi A_0^3 M^2/(4b^2)$, the paper prints
  $$A_0 \delta_{\mathrm{GR}} + \frac{3\pi A_0^3}{16}\,\delta_{\mathrm{GR}}^2 = \frac{1+\gamma}{2}\,\delta_{\mathrm{GR}}.$$
- **Exact computation & repair (`LensEquation.lean`)**: Since $M^2/b^2 = \delta_{\mathrm{GR}}^2 / 16$, the quadratic term is
  $$\frac{3\pi A_0^3}{4}\cdot\frac{\delta_{\mathrm{GR}}^2}{16} = \frac{3\pi A_0^3}{64}\,\delta_{\mathrm{GR}}^2$$
  (`weakDeflectionPaper_solarLimb_eq`), a factor-of-$4$ typo. Because $\delta_{\mathrm{GR}} = 8.492 \times 10^{-6}$, `ppn_quadratic_residual_bound` verifies that both $(3\pi A_0^3/64)\,\delta_{\mathrm{GR}}$ and $(3\pi A_0^3/16)\,\delta_{\mathrm{GR}}$ are strictly below $6 \times 10^{-6}$ (an order of magnitude smaller than the quoted uncertainty $\Delta A_0 = 6 \times 10^{-5}$ in `ppn_A0_solar_constraint`). For completeness, `ppn_corrected_weak_deflection_comparison` shows that inserting Formalization notes 2b–2c's $\pi(A_0 - 1) + A_0^4\delta_{\mathrm{GR}}$ tightens the solar-limb bound to $|A_0 - 1| < 3 \times 10^{-10}$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum_solarLimb_coeff_counterexample` (`LensEquation.lean`) proves `weakDeflectionPaper 1 1 1 = 4 + 3π/4 ≠ 4 + 3π`.

---

### Note 3: Shadow Static-Observer Limit and Sec. 5 EHT Bounds (`Sec. 5`)

### Formalization note 3a: Asymptotic Static-Observer Shadow Radius (`main.tex:631`, `eq:rshcomplete1`)

- **Source statement (`main.tex:631–635`)**: For a static observer at radial coordinate $r_O$, the angular shadow radius satisfies $r_{\mathrm{sh}}^{\mathrm{obs}}(r_O) = r_{\mathrm{ph}}\sqrt{f(r_O)/f(r_{\mathrm{ph}})}$. Setting $f(r_O) \to 1$ as $r_O \to \infty$, `main.tex:631` equates this asymptotic observable with $r_{\mathrm{sh}} := r_{\mathrm{ph}} / \sqrt{f(r_{\mathrm{ph}})} = 3\sqrt{3}|A_0| A_0^2 M$ (`lgtShadowRadius`).
- **Exact computation (`Shadow.lean`)**: Since $\lim_{r_O \to \infty} f(r_O) = 1/A_0^2$, the exact observer relation `lgtShadowObserver_eq` has limit
  $$\lim_{r_O \to \infty} r_{\mathrm{ph}} \sqrt{\frac{f(r_O)}{f(r_{\mathrm{ph}})}} = \frac{r_{\mathrm{sh}}}{A_0} = 3\sqrt{3} A_0^2 M \qquad (A_0 > 0)$$
  (`tendsto_lgtShadowObserver_atTop`). This matches `r_sh` only at $A_0 = 1$ (`erratum_shadowObserver_ne_of_A0_ne_one`). Meanwhile, the critical impact parameter $b_c = 3\sqrt{3} A_0^3 M$ (`lgtShadowRadius_eq_criticalImpact`) and angular diameter $2 b_c / D_{OL}$ (`lgtShadowAngularDiameter`) scale as $A_0^3$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum3_shadowObserver_counterexample` (`Shadow.lean`) proves at $A_0 = 2, m_S = 8\pi, m_P = 1$ that the static-observer limit is $12\sqrt{3}$, not $r_{\mathrm{sh}} = 24\sqrt{3}$.

### Formalization note 3b: Sec. 5 EHT $1\sigma$ Intervals for M87* and Sgr A* (`main.tex:656–661`)

- **Source statement (`main.tex:656–661`)**: Inverting $\theta_{\mathrm{sh}} = 6\sqrt{3} A_0^3 M/D$ (`lgtShadowAngularDiameter_eq_iff`), `main.tex:658` claims $A_0 \approx 1.04 \pm 0.08$ ($[0.96, 1.12]$) for M87* ($\theta_{\mathrm{sh}} = 42 \pm 3\,\mu\mathrm{as}$, $M = 6.5 \times 10^9 M_\odot$, $D = 16.8\,\mathrm{Mpc}$), and `main.tex:660` claims $A_0 \approx 0.98 \pm 0.14$ ($[0.84, 1.12]$) for Sgr A* ($\theta_{\mathrm{sh}} = 48.7 \pm 7\,\mu\mathrm{as}$, $M = 4.3 \times 10^6 M_\odot$, $D = 8.2\,\mathrm{kpc}$).
- **Exact computation (`Shadow.lean`)**: Exact monotonic interval inversion (`lgtShadowAngularDiameter_mem_Icc_iff`) gives:
  1. **M87\*** ($M/D \approx 3.8190\,\mu\mathrm{as}$): $\theta_{\mathrm{sh}} \in [39, 45]\,\mu\mathrm{as}$ forces $A_0 \in (0.994, 1.043)$ (matching Sec. 6.1's `Fig. 7(a)`), whereas $0.96$ and $1.12$ give $\theta_{\mathrm{sh}} < 39$ and $\theta_{\mathrm{sh}} > 45$ across all $M/D \in [3.81, 3.83]\,\mu\mathrm{as}$.
  2. **Sgr A\*** ($M/D \approx 5.1763\,\mu\mathrm{as}$): $\theta_{\mathrm{sh}} \in [41.7, 55.7]\,\mu\mathrm{as}$ forces $A_0 \in (0.918, 1.012)$, whereas $0.84$ and $1.12$ give $\theta_{\mathrm{sh}} < 41.7$ and $\theta_{\mathrm{sh}} > 55.7$ across all $M/D \in [5.15, 5.20]\,\mu\mathrm{as}$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum_sec5_eht_constraints_counterexample` (`Shadow.lean`) proves all four endpoint refutations and both enclosing $A_0$ intervals.

---

### Note 4: Strong Gravitational Lensing Coefficients, Integrand, and Flux Ratio (`Sec. 6`)

### Formalization note 4a: Tsukamoto $z = 1 - r_0/r$ Series Coefficients (`main.tex:712–715, 749`, `eq:x12`, `eq:x2ph`)

- **Source statement (`main.tex:712–715, 749`)**: The paper includes spurious $(1 - A(r_0))$ and $(1 - A(r_0))^2$ Bozza factors in `paperX1` / `paperX2` (`eq:x12`) and drops a square on $C'(r_{\mathrm{ph}})$ in `paperX2Ph` (`eq:x2ph`).
- **Exact computation & repair (`StrongLensing.lean`)**: Using the exact change of variables $z = 1 - r_0/r$ (`integral_Ioi_eq_tsukamoto`), the true expansion coefficients are `tsukamotoX1`, `tsukamotoX2At`, yielding `r_ph / √x₂(r_ph) = strongAbar` (`tsukamoto_rph_div_sqrt_x2_eq_strongAbar`), which equals $|A_0|$ for LGT (`strongAbar_lgt`, matching `main.tex:777`).
- **Counterexample**: `Papers.arxiv_2504_04331.erratum4a_paper_coefficients_counterexample` (`StrongLensing.lean`) shows even in Schwarzschild ($A_0 = 1, m_S = 8\pi, m_P = 1, r_{\mathrm{ph}} = 3$) that `paperX2 = 1`, `paperX2Ph = 6`, whereas `tsukamotoX2At = 9` and `strongAbar = 1` (and `paperX1 ≠ tsukamotoX1` at $r_0 = 31/10$).

### Formalization note 4b: Divergent-Integral Offset Argument (`main.tex:778`, `eq:kb_1`)

- **Source statement (`main.tex:778`)**: Inside $\bar k = A_0 \ln(\cdots) + I_R(r_{\mathrm{ph}}) - \pi$, `main.tex:778` prints the logarithm argument $2 + \frac{256 \pi^2 m_P^4}{27 A_0^6 m_S^2}$.
- **Exact computation & repair (`StrongLensing.lean`, `StrongLensingLimit.lean`)**: For $\mathfrak{L}(r) = C'(r)/C(r) - A'(r)/A(r)$, the photon-sphere identity is $r_{\mathrm{ph}}^2 \mathfrak{L}'(r_{\mathrm{ph}}) = 6$ identically in LGT (`lgt_rph_sq_deriv_logDeriv`), giving `I_D(r_0) + |A_0| \ln(b/b_c - 1) \to |A_0| \ln 6` (`lgt_tendsto_ID_asymptotic`), so the true $\bar k$ argument is $6$ rather than $2 + 4/(27 A_0^6 M^2)$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum4b_kbar_arg_counterexample` (`StrongLensing.lean`) proves at $A_0 = 1, m_S = 8\pi, m_P = 1$ that the paper's expression equals $58/27 \neq 6$.

### Formalization note 4c: Regular Strong-Lensing Integrand $I_R$ (`main.tex:782–791`, `eq:IR_0_integ`, `Fig. 4`)

- **Source statement (`main.tex:782`)**: The paper prints `paperIRIntegrand` (`eq:IR_0_integ`), whose sign/domain errors produce negative radicands for $A_0 = 1$ ($-18 + 3 + 9 = -6 < 0$), imaginary denominators at $A_0 = 2, z = 1/2$, and a spurious vanishing at $A_0 = 1/\sqrt{3}$ (visible as the cusp at $A_0 = 1/\sqrt{3}$ in `Fig. 4`, `M_IR_A0.pdf`).
- **Exact computation & repair (`StrongLensingLimit.lean`)**: Expanding $G(r_{\mathrm{ph}}, z) = (r_{\mathrm{ph}}^2/A_0^2)\, z^2 (1 - \tfrac{2}{3} z)$ (`lgtTsukPoly_eq_factor`), the true regular integrand is `lgtRegularIntegrand` $= 2|A_0|\bigl(\frac{1}{z\sqrt{1 - 2z/3}} - \frac{1}{z}\bigr)$, which is strictly positive on $(0, 1]$ for every $A_0 \neq 0$ and integrates analytically (`lgtRegularIntegral_eq`) to
  $$I_R(A_0) = 4 |A_0| \ln(3 - \sqrt{3}), \qquad \bar k(A_0) = |A_0|\bigl(\ln 6 + 4\ln(3 - \sqrt{3})\bigr) - \pi$$
  (`lgtStrongKbar_eq`, with $0.9496 < I_R(1) < 0.94961$ and $-0.40024 < \bar k(1) < -0.40022$, matching the Bozza Schwarzschild limit `lgtStrongDeflection_asymptotic`).
- **Counterexample**: `Papers.arxiv_2504_04331.erratum4c_IR_integrand_counterexample` (`StrongLensingLimit.lean`) exhibits all three failures at $A_0 = 1$, $A_0 = 2$, and $A_0 = 1/\sqrt{3}$.

### Formalization note 4d: Magnification Flux Ratio vs. Magnitude Scale (`Sec. 6.1`, `main.tex:873`, `eq:rmag_0`)

- **Source statement (`main.tex:873`)**: `eq:rmag_0` writes
  $$\tilde r = \frac{\mu_1}{\sum_{n=2}^{\infty} \mu_n} = 2.5 \log_{10}\bigl(\exp(2\pi / \bar a)\bigr).$$
- **Exact computation & repair (`LensEquation.lean`)**: Using exact geometric series (`strongFluxRatio_hasSum_and_eq`), the linear magnification flux ratio with $q = \exp(-2\pi/\bar a)$ and $\varepsilon_1 = \exp((\bar k - 2\pi)/\bar a)$ is
  $$\frac{\mu_1}{\sum_{n=2}^{\infty} \mu_n} = \frac{(1 - q^2)(1 + \varepsilon_1)}{q\,(1 + q + \varepsilon_1 q)} \approx \exp(2\pi/\bar a),$$
  whereas $2.5 \log_{10}(\exp(2\pi/\bar a)) = \tfrac{5\pi}{\bar a \ln 10}$ is the astronomical magnitude difference $r_{\mathrm{mag}} = 2.5 \log_{10} \tilde r$. Even after applying $2.5\log_{10}$ to the exact flux ratio, subleading $q$ and $\varepsilon_1$ terms keep the true ratio strictly below $\exp(2\pi)$ at $A_0 = 1$.
- **Counterexample**: `Papers.arxiv_2504_04331.erratum4d_rmag_counterexample` (`LensEquation.lean`) proves at $A_0 = 1$ ($\bar a = 1, \bar k = \text{lgtStrongKbar } 1$) both $500 < \mu_1 / \sum_{n\ge 2}\mu_n$ while `paperRmag 1 < 7`, and $\mu_1/\sum_{n\ge 2}\mu_n < e^{2\pi}$ so $(5/2)\log_{10}(\mu_1/\sum_{n\ge 2}\mu_n) < \text{paperRmag } 1$.

## Source & Attribution

- **Title**: *Shedding Light on Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory*
- **Author(s)**: Ali Övgün, Mohsen Fathi
- **Copyright**: Copyright © 2025 Ali Övgün, Mohsen Fathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04331 (`arXiv:2504.04331v2`); DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063; Nucl. Phys. B 1018, 117063 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Fidelity

- **Source text**: `main.tex` (934 compiled lines, English, `arXiv:2504.04331v2`), cross-checked with its compiled PDF figures (`T1.pdf`, `wd1.pdf`, `shadow1.pdf`, `M_IR_A0.pdf`, `M_alpha_strong.pdf`, `M_Erings_M87.pdf`, `M_Erings_SgrA.pdf`, `M_EHT_M87.pdf`, `M_EHT_SgrA.pdf`).
- **Canonical carriers**:
  - `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `.leviCivitaConnection`, `.curvatureTensor`, `.ricciTensor`, `.scalarCurvature`, `.IsKillingField`, `.IsLocalIsometry`, and `.IsPseudoGeodesicCurveOn` on `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` (`PaperLib.Geometry.PseudoRiemannian.Geodesic`).
  - `Bundle.ContMDiffRiemannianMetric`, `TauCeti.WithMetric`, and `TauCeti.Manifold.geodesicCurvature`.
  - Mathlib Bochner/improper/interval integration, complex contour parametrization, `HasDerivAt`, `Asymptotics.IsBigO`, `Filter.Tendsto`, and geometric `HasSum`.
- **Source repairs**: Where `arXiv:2504.04331v2` contains algebraic or asymptotic slips (Formalization notes 1a–1b, 2a–2d, 3a–3b, and 4a–4d), the formalization proves explicit Lean counterexamples under standard Lean axioms together with the sharp corrected formulas and all downstream results. See [Formalization Notes](#formalization-notes) for details.
- **Numerical figures and conclusion**: All mathematical trends plotted in Figures 1–7 (monotonicity in $m_S$ and $|A_0|$ for $T_H$, weak and strong lensing curves, shadow radius scaling, Einstein ring ordering for $0 < A_0 \le 1$, and EHT $1\sigma$ angular-diameter bands for M87* and Sgr A*) and the Formalization note 4c cusp artifact in `Fig. 4` (`M_IR_A0.pdf`) are captured rigorously via exact monotonicity/inversion theorems and concrete numerical witness bounds; pure aesthetic/plotting mechanics and the prose summary in `Sec. 7` (`Conclusion`) introduce no separate mathematical claims beyond Sections 2–6.

---

## Module Map

| Module | Paper Coverage | Lines |
| --- | --- | ---: |
| `Papers/arxiv_2504_04331.lean` | Root re-export umbrella (`Papers.arxiv_2504_04331`) | — |
| `Papers/arxiv_2504_04331/DiagMetric.lean` | Diagonal metrics, Levi-Civita connection, Christoffel symbols | 704 |
| `Papers/arxiv_2504_04331/DiagCurvature.lean` | Lorentzian signature, Riemann/Ricci/scalar & Kretschmann scalar | 574 |
| `Papers/arxiv_2504_04331/DiagSymmetry.lean` | Killing fields, local-isometry curvature invariance, geodesics, $\kappa$ | 528 |
| `Papers/arxiv_2504_04331/Defs.lean` | LGT lapse `f(r)`, horizons, `lgtMetric4D`, `schwMetric4D`, 2D/3D metrics | 857 |
| `Papers/arxiv_2504_04331/CurvatureAndHorizon.lean` | Sec. 2: $I_5$, $I_3$, 4D $R$ & $K$, non-isometry, rescaling obstruction, Formalization note 1a | 1017 |
| `Papers/arxiv_2504_04331/HawkingRadiation.lean` | Sec. 3: Jacobi metric, WKB tunneling contour, $T_H$, Killing $\kappa$, Fig. 1 | 797 |
| `Papers/arxiv_2504_04331/WeakLensing.lean` | Sec. 4 & 4.1: optical Gauss–Bonnet, null orbital ODE, Formalization notes 2a–2c | 1472 |
| `Papers/arxiv_2504_04331/Shadow.lean` | Sec. 5: $r_{\mathrm{ph}}$, $r_{\mathrm{sh}}$, $K$ distinction, Formalization notes 1b, 3a–3b, Fig. 3 | 1107 |
| `Papers/arxiv_2504_04331/StrongLensing.lean` | Sec. 6: Tsukamoto integral, $I_D$, $\bar a$, $r_{\mathrm{ph}}^2\mathfrak{L}' = 6$, Formalization notes 4a–4b | 762 |
| `Papers/arxiv_2504_04331/StrongLensingLimit.lean` | Sec. 6: asymptotic limit, $I_R$, $\bar k$, Schwarzschild bounds, Formalization note 4c, Fig. 4–5 | 1479 |
| `Papers/arxiv_2504_04331/LensEquation.lean` | Sec. 4 weak profile (Fig. 2) & PPN (Formalization note 2d), Sec. 6.1 lens eq., $\mu_n$, Formalization note 4d, Fig. 6–7 | 1066 |

---

## Mathematical Inventory

### General Diagonal Riemannian & Lorentzian Infrastructure (`DiagMetric`, `DiagCurvature`, `DiagSymmetry`, `Defs`)
- `diagMetric`, `diagRiemannianMetric`: $C^\infty$ nondegenerate diagonal metrics on open subsets $U \subseteq \mathbb{R}^n$, with explicit Levi-Civita Christoffel symbols `diagChristoffel` (`diagMetric_leviCivita_coordVec`), signature `diagMetric_signature`, Lorentzian criterion `diagMetric_isLorentzianMetric`, Riemann/Ricci/scalar curvature (`diagMetric_curvatureTensor_coordVec`, `diagMetric_ricciTensor_coordVec`, `diagMetric_scalarCurvature`), and Kretschmann invariant `kretschmannScalar` (`diagMetric_kretschmannScalar`).
- `diagMetric_isKillingField_coordVec`, `isLocalIsometry_scalarCurvature_map`, `isLocalIsometry_kretschmannScalar_map`, `diagMetric_isPseudoGeodesicCurveOn_iff_of_isOpen`, `diagRiemannianMetric_geodesicCurvature_eq`.
- `lgtMass`, `lgtLapse` ($f(r) = 1/A_0^2 - m_S/(4\pi m_P^2 r)$), `lgtHorizon` ($r_h = 2 A_0^2 M$), `lgtPhotonRadius` ($r_{\mathrm{ph}} = 3 A_0^2 M$), `lgtCriticalImpact` ($b_c = 3\sqrt{3} A_0^3 M$), `lgtSurfaceGravity`, `lgtHawkingTemp`, `lgtMetric4D`, `schwMetric4D`, `lgtInducedMetric2D`, `lgtJacobiMetric`, `lgtOpticalMetric`.

### Section 2: Black Holes in LGT & Curvature Invariants (`CurvatureAndHorizon.lean`, `Shadow.lean`)
- 2D $(t,r)$-induced invariants `lgtInduced2D_kretschmannScalar`, `lgtInduced2D_I5` (horizon root at $r = r_h$, `lgtInduced2DI5Radial_eq_zero_iff`), and `lgtInduced2D_I3` (horizon root at $r = r_h$, `lgtInduced2DI3Radial_eq_zero_iff`).
- 4D scalar curvature `lgtMetric4D_scalarCurvature` ($2(1 - 1/A_0^2)/r^2$) and Kretschmann scalar `lgtMetric4D_kretschmannScalar`, Schwarzschild limit (`lgtMetric4D_isLocalIsometry_schwMetric4D` for $A_0^2 = 1$), global non-isometry theorem `lgtMetric4D_not_isLocalIsometry_schwMetric4D` ($A_0^2 \neq 1$), 2D $(t,r)$-sector rescaling isometry `lgtInducedMetric2D_rescaling_isLocalIsometry`, 4D diagonal rescaling obstruction `lgtDiag4D_diagonal_rescaling_obstruction`, exact 4D trial-rescaling pullback `lgt_trialRescaling_pullback` (`Shadow.lean`), **Formalization note 1a** `erratum1_scalarCurvature_counterexample`, and **Formalization note 1b** `erratum_sec2_trialRescaling_counterexample` (`Shadow.lean`).

### Section 3: Hawking Radiation via Jacobi Metric (`HawkingRadiation.lean`)
- Equatorial Jacobi geodesic reduction `lgtJacobiMetric_radial_speed_sq` and outgoing radial momentum `lgtRadialMomentum_lgtLapse_outgoing`.
- Near-horizon pole expansion `lgtLapse_inv_sub_pole_isBigO`, `lgtRadialIntegrand_sub_pole_isBigO` (which proves an $O(1)$ remainder rather than `eq:NearHorizonAction`'s printed $O(r - r_H)$ due to the exact $E A_0^2$ constant term, while still proving the vanishing integral limit `tendsto_lgtNearHorizonErrorIntegral_zero` as $\varepsilon \to 0$), complex semicircular contour evaluation `lgtContourIntegral_upper`/`_lower`, WKB tunneling rate `lgtTunnelingRate_boltzmann`, Hawking temperature $T_H = m_P^2 / (A_0^4 m_S) = 1/(8\pi M A_0^4)$ with strict antitone monotonicity in $m_S$ and $|A_0|$ (`Fig. 1`), and 4D Killing surface gravity `lgtMetric4D_killingSurfaceGravity_tendsto_horizon`.

### Section 4: Weak Deflection, Optical Geometry, Null Geodesics, and PPN (`WeakLensing.lean`, `LensEquation.lean`)
- Optical Gaussian curvature `lgtOpticalMetric_gaussianCurvature`, circular geodesic curvature `geodesicCurvature_opticalCircleWithMetric_eq`, large-$R$ limits `1/A₀²`, `A₀`, `1/A₀` (**Formalization note 2a**: `erratum2a_circle_limits_counterexample`), and optical area expansion `opticalAreaElement_isBigO`.
- Truncated Gauss–Bonnet bulk evaluation `paper_weakDeflection_truncated_integral_eq_mass` vs. repaired asymptotic Gauss–Bonnet deflection $\pi(A_0 - 1) + 4 A_0^4 M/b$ (**Formalization note 2b**: `lgt_corrected_gaussBonnet_deflection_iff`).
- Exact 4D equatorial null geodesic conservation laws (`energyAlong_const_of_isPreconnected`, `angMomAlong_const_of_isPreconnected`), orbital ODEs (`orbital_eq_firstOrder`, `orbital_eq_secondOrder`), repaired unperturbed orbit `u₀_true_solves_both`, and **Formalization note 2c** (`erratum2c_u₀_paper_counterexample`, `erratum2c_deflection_mismatch`).
- Weak-deflection `b`- and `A₀`-profile (`Fig. 2`, `LensEquation.lean`): `weakDeflectionPaper_pos`, `weakDeflectionPaper_strictAntiOn_b`, `weakDeflectionPaper_strictMonoOn_A0`, `weakDeflectionCorrected_fig2_properties`, and `weakDeflection_fig2_witness`.
- Solar-limb PPN constraint `ppn_A0_solar_constraint` ($A_0 = 0.99996 \pm 0.00006$), **Formalization note 2d** `erratum_solarLimb_coeff_counterexample` ($3\pi A_0^3/64$ vs. printed $3\pi A_0^3/16$), residual justification `ppn_quadratic_residual_bound` ($< 6 \times 10^{-6}$), and comparison `ppn_corrected_weak_deflection_comparison` ($|A_0 - 1| < 3 \times 10^{-10}$ under $\pi(A_0 - 1) + A_0^4\delta_{\mathrm{GR}}$).

### Section 5: Black Hole Shadow & EHT Radius (`Shadow.lean`)
- Equatorial photon Lagrangian `lgtMetric4D_isNull_iff_equatorialLagrangian`, radial photon potential `lgtShadowH2`, photon sphere $r_{\mathrm{ph}} = 3 A_0^2 M$ (`deriv_lgtShadowH2_eq_zero_iff`), instability (`lgtEffectivePotential_instability`), shadow radius $r_{\mathrm{sh}} = 3\sqrt{3}|A_0|A_0^2 M$ (`lgtShadowRadius_strictMonoOn_A0`, `Fig. 3`), static-observer limit `tendsto_lgtShadowObserver_atTop` (**Formalization note 3a**: `erratum3_shadowObserver_counterexample`), EHT angular diameter `lgtShadowAngularDiameter_mem_Icc_iff`, Sec. 5 EHT endpoint refutations **Formalization note 3b** `erratum_sec5_eht_constraints_counterexample`, and 4D Kretschmann radial profile `lgtKretschmannRadial_ne_schw_of_sq_ne_one` + `lgt_eq18_rescaling_obstruction` / `lgt_trialRescaling_pullback` (**Formalization note 1b**).

### Section 6 & 6.1: Strong Lensing, Integrals, Lens Equation, Einstein Rings, and EHT `2 θ_∞` (`StrongLensing.lean`, `StrongLensingLimit.lean`, `LensEquation.lean`)
- Exact deflection integral and Tsukamoto change of variables `integral_Ioi_eq_tsukamoto`, `I_D` evaluation `strongDivIntegral_eq`, **Formalization note 4a** `erratum4a_paper_coefficients_counterexample`, `strongAbar_lgt` ($\bar a = |A_0|$), `lgt_rph_sq_deriv_logDeriv` ($r_{\mathrm{ph}}^2\mathfrak{L}'(r_{\mathrm{ph}}) = 6$), **Formalization note 4b** `erratum4b_kbar_arg_counterexample`.
- Quadratic impact-parameter asymptotic `lgtStrongImpact_asymptotic`, divergent integral limit `lgt_tendsto_ID_asymptotic`, analytic regular integral $I_R(A_0) = 4|A_0|\ln(3 - \sqrt{3})$ (`lgtRegularIntegral_eq`), full strong-deflection limit `lgtStrongDeflection_asymptotic`, `b`-profile `lgtStrongDeflectionProfile` (strictly decreasing on $(b_c, \infty)$ via `lgtStrongDeflectionProfile_strictAntiOn`, $+ \infty$ limit `lgtStrongDeflectionProfile_tendsto_atTop`, sign-crossing threshold `lgtStrongDeflectionProfile_sign_iff`, and `lgtStrongDeflectionProfile_fig5_witness` for `Fig. 5`), Schwarzschild numeric bounds `lgtRegularIntegral_one_bounds` and `lgtStrongKbar_one_bounds`, and **Formalization note 4c** `erratum4c_IR_integrand_counterexample` (`Fig. 4`).
- Lens equation (`strongDeflectionApprox_eq_lgtStrongDeflectionProfile`, `strongDeflectionApprox_eq_two_pi_mul_iff`, `strongDeflectionApprox_sub_hasDerivAt`, `strongLensEq_linearized_solve`), relativistic Einstein rings `lgtEinsteinRing_strictMonoOn` & `lgtEinsteinRing_le_schw` (`Fig. 6`), image magnifications `strongMag_strictAnti_nat`, asymptotic convergence `tendsto_strongImages_atTop`, image separation `strongImageSep_sub_approx`, exact geometric `HasSum` flux ratio `strongFluxRatio_hasSum_and_eq`, **Formalization note 4d** `erratum4d_rmag_counterexample`, and EHT `2 θ_∞` bounds with M87* and Sgr A* witnesses (`eht_M87_and_SgrA_two_thetaInf_witness`, `Fig. 7`).

---
