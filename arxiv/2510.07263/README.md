# Painlevé–Gullstrand Coordinates for Kiselev Black Holes (`arXiv:2510.07263v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, coordinate identity, horizon-structure formula, radial monotonicity/asymptotic property, and thermodynamic law in Bijan Bagchi and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_07263`, with zero external megatheorems and zero unproved conjecture hypotheses.

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing Bijan Bagchi and Sauvik Sen, *"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`, `main.tex`). Each entry cites the exact compiled location in `arXiv:2510.07263v2`, states the mathematical discrepancy concisely, and points to both a compiling Lean 4 counterexample satisfying the paper's standing physical assumptions and the corresponding amended statement inside `namespace Papers.arxiv_2510_07263`.

---

### 1. Radiation Horizon Reality Condition (`main.tex`, Subsection 2.1, line 168)

- **Compiled source statement (`arXiv:2510.07263v2`, line 168, immediately after Eq. (11))**:
  > *"The condition of the reality of the square root terms in (11) leads to $M \geq (Q^2-\alpha)$ and $|Q| \geq \alpha$."*
- **Note**:
  In Eq. (11) (line 165), $r_{\pm}^{\mathrm{rad}} = M \pm \sqrt{M^2 - (Q^2 - \alpha)}$, so the radicand is real (non-negative) if and only if $Q^2 - \alpha \le M^2$. Neither half of the printed conjunction $M \ge Q^2 - \alpha \land |Q| \ge \alpha$ is necessary or sufficient on the physical domain $M > 0, Q > 0, \alpha > 0$:
  1. At $(M, Q, \alpha) = (1, 1/4, 1/2)$, the radicand is $1^2 - (1/16 - 1/2) = 23/16 > 0$, yet $|Q| = 1/4 < 1/2 = \alpha$.
  2. At $(M, Q, \alpha) = (2, 2, 1/2)$, the radicand is $4 - (4 - 1/2) = 1/2 > 0$, yet $M = 2 < 7/2 = Q^2 - \alpha$.
  3. Conversely, at $(M, Q, \alpha) = (3/5, 4/5, 1/20)$, both $M = 3/5 \ge 59/100 = Q^2 - \alpha$ and $|Q| = 4/5 \ge 1/20 = \alpha$ hold, yet $M^2 - (Q^2 - \alpha) = 9/25 - 59/100 = -23/100 < 0$.
- **Lean counterexamples** (`Papers/arxiv-2510.07263/KiselevRadiation.lean`):
  - `erratum_horizon_reality_counterexample_abs_pos_charge`, `erratum_horizon_reality_counterexample_abs`, `erratum_horizon_reality_counterexample_mass`, `erratum_horizon_reality_not_necessary`, `erratum_horizon_reality_not_necessary_pos_charge`
  - `erratum_horizon_reality_counterexample_converse`, `erratum_horizon_reality_not_sufficient`
- **Amended statement** (`Papers/arxiv-2510.07263/KiselevRadiation.lean`):
  - `exists_pos_kiselevRadLapse_eq_zero_iff`: for $M > 0$, $(\exists r > 0,\; f_{\mathrm{rad}}(r) = 0) \iff Q^2 - \alpha \le M^2$.

---

### 2. Dust Horizon Vieta Sum and Harmonic Barrier Ratio (`main.tex`, Subsection 2.2, lines 310 & 315–316)

- **Compiled source statements (`arXiv:2510.07263v2`, lines 309–317)**:
  $$r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-} = 2(M + \alpha), \qquad \frac{r^{\mathrm{dust}}_{+} r^{\mathrm{dust}}_{-}}{r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-}} = \frac{Q^2}{2(M + \alpha)}.$$
- **Note**:
  From Eq. (18) (line 304), $r^{\mathrm{dust}}_{\pm} = \frac{1}{2}\bigl((2M + \alpha) \pm \sqrt{(2M + \alpha)^2 - 4Q^2}\bigr)$, so adding the two roots cancels the radical and divides by $2$ to give $r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-} = 2M + \alpha$ rather than $2(M + \alpha) = 2M + 2\alpha$ whenever $\alpha \neq 0$. Consequently, combined with the exact product $r^{\mathrm{dust}}_{+} r^{\mathrm{dust}}_{-} = Q^2$, the harmonic ratio equals $Q^2 / (2M + \alpha)$ rather than $Q^2 / (2(M + \alpha))$ for $\alpha \neq 0, Q \neq 0$. At the paper's benchmark $(M, Q, \alpha) = (1, 3/4, 1/2)$, $r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-} = 5/2 \neq 3$ and $(r^{\mathrm{dust}}_{+} r^{\mathrm{dust}}_{-}) / (r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-}) = 9/40 \neq 3/16$.
- **Lean counterexamples** (`Papers/arxiv-2510.07263/KiselevDust.lean`):
  - `kiselevDustHorizonSum_counterexample`, `kiselevDustHorizonRatio_counterexample`
  - `kiselevDustHorizonVieta_source_claim_iff`, `kiselevDustHorizonRatio_eq_source_claim_iff`
- **Amended statements** (`Papers/arxiv-2510.07263/KiselevDust.lean`):
  - `kiselevDustOuterHorizon_add_inner`: $r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-} = 2M + \alpha$.
  - `kiselevDustHorizonRatio`: $(r^{\mathrm{dust}}_{+} r^{\mathrm{dust}}_{-}) / (r^{\mathrm{dust}}_{+} + r^{\mathrm{dust}}_{-}) = Q^2 / (2M + \alpha)$.

---

### 3. Dust Modified Shift Velocity at Peak Radius $r_0$ (`main.tex`, Subsection 2.2, line 325)

- **Compiled source statement (`arXiv:2510.07263v2`, line 325)**:
  > *"The shift function $v(r)$ has a maximum at the point $r=r_0$ where the velocity is zero."*
- **Note**:
  At $r_0 = 2Q^2 / (2M + \alpha)$ (line 327), it is the radial **derivative** $v'(r_0)$ (equivalently $(v^2)'(r_0)$) that vanishes, whereas Eq. (line 331) immediately evaluates $v(r_0) = \sqrt{(1+\lambda)\bigl(\frac{(2M+\alpha)^2}{4Q^2} + \lambda\bigr)}$, which is strictly positive throughout the admissible parameter domain $(P \cap Q) \cup (R \cap S)$. For example, at $(M, Q, \alpha, \lambda) = (1, 3/4, 1/2, 10)$, $r_0 = 9/20$, $v'(9/20) = 0$, and $v(9/20) > 0$.
- **Lean counterexamples & amended statements** (`Papers/arxiv-2510.07263/KiselevDustDynamics.lean`):
  - `erratum_dust_peak_velocity_nonzero`, `erratum_dust_peak_velocity_nonzero_benchmark`, `deriv_kiselevDustModShift_extremumRadius`

---

### 4. Figure 4(b) Subcaption Quintessence Parameter (`main.tex`, Subsection 2.2, line 386)

- **Compiled source statement (`arXiv:2510.07263v2`, lines 385–392, Figure 4)**:
  Subfigure 4(b) includes `vDust_0.5.pdf` with subcaption `(b) α = 0.1` (line 386), while the main caption (line 391) states $M = 1$, $Q = 0.75$, and `(b) r_0 = 0.45`.
- **Note**:
  For $M = 1$ and $Q = 3/4$, Eq. (22) (line 327) gives $r_0(\alpha) = 2Q^2 / (2M + \alpha) = 9 / (8(2 + \alpha))$. Substituting $\alpha = 1/10$ yields $r_0 = 15/28 \approx 0.5357 \neq 9/20$, whereas $\alpha = 1/2$ (matching the filename `vDust_0.5.pdf` and the companion $\alpha = 0.5$ panels throughout Figures 1–3) yields $r_0 = 9/20 = 0.45$.
- **Lean counterexample & repaired calculation** (`Papers/arxiv-2510.07263/KiselevDustDynamics.lean`):
  - `erratum_fig4b_subcaption_extremumRadius`, `kiselevDustExtremumRadius_benchmark_half_alpha`

---

### 5. Radiation Extremal Remnant Mass Condition (`main.tex`, Section 3, line 417)

- **Compiled source statement (`arXiv:2510.07263v2`, line 417)**:
  > *"This remnant mass for the radiation scenario at which the temperature goes to zero is the extremal case in which the condition $M = Q^2 - \alpha$ is satisfied."*
- **Note**:
  From Eq. (25) (line 411), $T_H^{\mathrm{rad}} = \frac{\sqrt{M^2 - (Q^2 - \alpha)}}{2\pi (r_+^{\mathrm{rad}})^2}$ for $r_+^{\mathrm{rad}} > 0$, so $T_H^{\mathrm{rad}} = 0$ holds if and only if $M^2 = Q^2 - \alpha$ (i.e., $M = \sqrt{Q^2 - \alpha}$ for $M > 0$), missing the exponent $2$ on $M$:
  1. At $(M, Q, \alpha) = (2, 2, 2)$, $M = 2 = 4 - 2 = Q^2 - \alpha$, yet $M^2 - (Q^2 - \alpha) = 2 > 0$ and $T_H^{\mathrm{rad}}(2, 2, 2) > 0$.
  2. At $(M, Q, \alpha) = (1/2, 1, 3/4)$, $M^2 = 1/4 = Q^2 - \alpha$ gives $T_H^{\mathrm{rad}}(1/2, 1, 3/4) = 0$, yet $M = 1/2 \neq 1/4 = Q^2 - \alpha$.
- **Lean counterexamples** (`Papers/arxiv-2510.07263/HawkingTemperature.lean`):
  - `erratum_rad_extremal_temp_counterexample_nonzero`, `erratum_rad_extremal_temp_not_sufficient`
  - `erratum_rad_extremal_temp_counterexample_zero`, `erratum_rad_extremal_temp_not_necessary`
- **Amended statements** (`Papers/arxiv-2510.07263/HawkingTemperature.lean`):
  - `kiselevRadHawkingTemp_eq_zero_iff`: for $r_+^{\mathrm{rad}} > 0$ and $Q^2 - \alpha \le M^2$, $T_H^{\mathrm{rad}}(M, Q, \alpha) = 0 \iff M^2 = Q^2 - \alpha$.
  - `kiselevRadHawkingTemp_extremalMass`: $T_H^{\mathrm{rad}}(\sqrt{Q^2 - \alpha}, Q, \alpha) = 0$ for $\alpha < Q^2$.

---

### 6. Geometric Prefactor $4\pi$ in Radiation Entropy as $Q \to \sqrt{\alpha}$ (`main.tex`, Section 3 line 434 & Section 4 line 802)

- **Compiled source statements (`arXiv:2510.07263v2`, lines 434 and 802)**:
  > *"It is interesting to see that as $Q \rightarrow \sqrt{\alpha}$, the radiation entropy approaches the square of the mass value."* (line 434; repeated verbatim in Section 4, line 802.)
- **Note**:
  In Eq. (28) (line 430), $S^{\mathrm{rad}}(M, Q, \alpha) = \pi\bigl(M + \sqrt{M^2 - (Q^2 - \alpha)}\bigr)^2$. Setting $Q = \sqrt{\alpha}$ ($\alpha \ge 0, M > 0$) cancels $Q^2 - \alpha = 0$ and yields the $\alpha$-independent Schwarzschild entropy $S^{\mathrm{rad}}(M, \sqrt{\alpha}, \alpha) = \pi(2M)^2 = 4\pi M^2 \neq M^2$ (matching the plotted curve height $4\pi \approx 12.57$ at $M = 1$ in `EntropyRad_charge_0.5.pdf`), so the prose omits the constant geometric prefactor $4\pi$.
- **Lean counterexamples** (`Papers/arxiv-2510.07263/BlackHoleEntropy.lean`):
  - `erratum_rad_entropy_sqrt_alpha_ne_sq`, `erratum_tendsto_rad_entropy_sqrt_alpha_not_sq`, `erratum_rad_entropy_sqrt_alpha_benchmark`
- **Amended statements** (`Papers/arxiv-2510.07263/BlackHoleEntropy.lean`):
  - `kiselevRadEntropy_sqrt_alpha`, `tendsto_kiselevRadEntropy_sqrt_alpha`: $\lim_{Q \to \sqrt{\alpha}} S^{\mathrm{rad}}(M, Q, \alpha) = 4\pi M^2$ for $M \ge 0, \alpha \ge 0$.

---

### 7. Radiation vs. Dust Horizon-Gap Comparison (`main.tex`, Section 4, line 800)

- **Compiled source statement (`arXiv:2510.07263v2`, line 800)**:
  > *"Specifically, we note that, as in the radiation case, the constraints on $\lambda$ show that the gap between the inner and outer horizons is much wider and enhanced when compared to its dust counterpart. This indicates that Kiselev black hole carrying charge having a radiation-dominated background has a much wider horizon barrier as compared to the dust case."*
- **Note**:
  With $\Delta r_{\mathrm{rad}} = r_+^{\mathrm{rad}} - r_-^{\mathrm{rad}} = 2\sqrt{M^2 - (Q^2 - \alpha)}$ and $\Delta r_{\mathrm{dust}} = r_+^{\mathrm{dust}} - r_-^{\mathrm{dust}} = \sqrt{(2M + \alpha)^2 - 4Q^2}$, when both discriminants are non-negative their squared difference satisfies the exact identity
  $$(\Delta r_{\mathrm{rad}})^2 - (\Delta r_{\mathrm{dust}})^2 = \alpha(4 - 4M - \alpha),$$
  independent of $Q$ and $\lambda$. Hence for $\alpha > 0$, $\Delta r_{\mathrm{rad}} > \Delta r_{\mathrm{dust}}$ holds if and only if $\alpha < 4(1 - M)$ (which requires $M < 1$). Whenever $M \ge 1$ and $\alpha > 0$ — including the paper's primary benchmark $(M, Q, \alpha) = (1, 3/4, 1/2)$ used in Figures 1–4 — the inequality reverses strictly: $\Delta r_{\mathrm{rad}} = \sqrt{15}/2 \approx 1.9365 < 2 = \Delta r_{\mathrm{dust}}$.
- **Lean counterexample** (`Papers/arxiv-2510.07263/KiselevDustDynamics.lean`):
  - `erratum_summary_horizon_gap_counterexample`
- **Amended statements** (`Papers/arxiv-2510.07263/KiselevDustDynamics.lean`):
  - `kiselevRadHorizonGap_sq_sub_dustHorizonGap_sq`, `kiselevDustHorizonGap_lt_radHorizonGap_iff`, `kiselevRadHorizonGap_lt_dustHorizonGap_of_one_le_mass`

## Source & Attribution

- **Title**: *Painlevé-Gullstrand coordinates for Kiselev black holes*
- **Author(s)**: Bijan Bagchi, Sauvik Sen
- **Copyright**: Copyright © 2026 Bijan Bagchi, Sauvik Sen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07263 (`arXiv:2510.07263v2`); *J. Theor. Exp. Appl. Phys.* **2**(3), 01–14 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carrier Architecture

The formalization covers Sections 1–4 of `arXiv:2510.07263v2` under standard Lean axioms:

1. **Modified Painlevé–Gullstrand ADM Geometry & Lorentzian Manifold Metrics**:
   - The general $(1+3)$ Arnowitt–Deser–Misner (ADM) bilinear/quadratic forms (`admMetric`, `admBilinForm`, `admQuadraticForm`) and the spherically symmetric acoustic-like Painlevé–Gullstrand form (`pgADMMetric`, `pgADMQuadraticForm`), linked via the inward radial shift vector $\mathcal{N}^i = (-v, 0, 0)$ (`pgADMMetric_eq_admMetric`).
   - Exact Fréchet derivative (`hasFDerivAt_pgTimeShiftMap`) and matrix congruence pullback (`pgTimeShift_diagonalize`, `pgTimeShift_pgMetric_eq_staticSphereMetric`) of the time-shift diffeomorphism $t = \bar{t} - G(r)$ with $G'(r) = g(r) = v(r)/(\mathcal{N}^4(r) - v^2(r))$ and $\alpha_{rr} = 1/\mathcal{N}^2$, promoted to a genuine manifold-level local Lorentzian isometry (`isLocalIsometry_pgTimeShiftMap` on `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry`) away from the static horizon locus $f(r) = 0$.
   - Horizon-regular volume determinant $\det g_{\mathrm{PG}} = -r^4 \sin^2\theta$ (`det_pgMetric`), explicit orthonormal tetrad (`pgLorentzFrame`), Sylvester signature $(1, 3)$ (`sigPos_pgQuadraticForm`, `sigNeg_pgQuadraticForm`), and smooth Lorentzian manifold metrics (`pgSpacetimeMetricNeg`, `kiselevPGSpacetimeMetricNeg` satisfying `TauCeti.Manifold.IsLorentzianMetric 3`) extending smoothly across event and Cauchy horizons where $f(r) = 0$.

2. **Charged Kiselev Black Holes Surrounded by Radiation ($\omega = 1/3$) and Dust ($\omega = 0$)**:
   - General charged Kiselev lapse $f(r) = 1 - 2M/r + Q^2/r^2 - \alpha/r^{3\omega+1}$ (`kiselevLapse`) and its exact specializations to radiation (`kiselevRadLapse`) and dust (`kiselevDustLapse`).
   - Outer and inner horizon radii $r_\pm$, quadratic root characterizations, Vieta sum/product identities, harmonic barrier bounds $r_+ r_- / (r_+ + r_-) < r_-$, strict widening of $r_+ - r_-$ with quintessence $\alpha$, and exact comparison $(r_+^{\mathrm{rad}} - r_-^{\mathrm{rad}})^2 - (r_+^{\mathrm{dust}} - r_-^{\mathrm{dust}})^2 = \alpha(4 - 4M - \alpha)$.
   - Modified Painlevé–Gullstrand shift profiles $\mathcal{N}^2 = 1 + \lambda$, global extrema at $r_0$, admissible parameter domains $(A \cap B) \cup (C \cap D)$ and $(P \cap Q) \cup (R \cap S)$, radial monotonicity and sign intervals of $f(r)$ and $v(r)$, asymptotic saturation $v(r) \to \sqrt{(1+\lambda)\lambda}$ as $r \to \infty$, interior halt radii $0 < r_{\mathrm{halt}} < r_-$ on the physical branch (penetrating monotonically toward $r = 0$ as $\lambda \to \infty$) contrasted with $r \to 0^+$ divergence on the unphysical $\lambda < -1$ branch, extremal Reissner–Nordström reduction, explicit rational benchmark evaluations at $(M, Q) = (1, 3/4)$, $\alpha \in \{0, 1/2\}$, $\lambda \in \{10, 50\}$, and horizon-spanning smooth Lorentzian charts containing $r_-$, $r_0$, and $r_+$ simultaneously.

3. **Thermodynamic Analysis (Hawking Temperature & Bekenstein–Hawking Entropy)**:
   - Surface-gravity Hawking temperature $T_H = f'(r_+)/(4\pi)$ (`hawkingTemp`) evaluated in closed form (`hawkingTemp_kiselevRadLapse`, `hawkingTemp_kiselevDustLapse`) and single-fraction form for both sectors, reducing to Reissner–Nordström at $\alpha = 0$ and Schwarzschild $1/(8\pi M)$ when $Q^2 = \alpha$ (radiation) or $Q = 0, \alpha = 0$ (dust).
   - Strict positivity in the non-extremal regime, vanishing at the extremal remnant mass (`kiselevRadExtremalMass`, `kiselevDustExtremalMass`), unimodal mass dependence peaking at explicit critical masses (`kiselevRadPeakMass`, `kiselevDustPeakMass`) before decaying to $0$ as $M \to \infty$, strict $\alpha$-monotonicity of the radiation peak height (including the exact $3\times$ ratio at $Q = 3/4, \alpha = 1/2$ relative to $\alpha = 0$) versus $\alpha$-invariance of the interior dust peak height, and charge variation contrasting the radiation valley dip at $Q = 0$ for $\alpha > 0$ (with maxima $1/(8\pi M)$ at $Q = \pm\sqrt{\alpha}$ and decay $T_H^{\mathrm{rad}} \to 0$ as $\alpha \to \infty$) against the universal dust peak $1/(4\pi(2M+\alpha))$ at $Q = 0$.
   - Horizon area $A = 4\pi r_+^2$ and Bekenstein–Hawking entropy $S = A/4 = \pi r_+^2$ (`kiselevRadEntropy`, `kiselevDustEntropy`), exact $Q \to \sqrt{\alpha}$ limits ($4\pi M^2$ independent of $\alpha$ for radiation versus strictly $\alpha$-increasing for dust), strict monotonicity in $M$, $\alpha$, and $|Q|$, uncharged maxima at $Q = 0$, and extremal residual lower bounds.

Several minor statement discrepancies in `arXiv:2510.07263v2` (such as algebraic typos in intermediate inequalities, Vieta sums, or prose summaries) were encountered during formalization; each is documented with a compiling counterexample and sharp amended theorem in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section in `arXiv:2510.07263v2` | Lean 4 module | Summary |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv-2510.07263.lean` | Public umbrella exporting all seven modules |
| Sec. 1 (Eqs. (1)–(7)), Sec. 2 (Eq. (8)), Sec. 4 | `Papers/arxiv-2510.07263/PainleveGullstrand.lean` | ADM & modified PG quadratic forms, time-shift pullback & local Lorentzian isometry, horizon-regular determinant & signature $(1,3)$, general Kiselev PG metric |
| Sec. 2.1 (Eqs. (9), (11), (14)) | `Papers/arxiv-2510.07263/KiselevRadiation.lean` | Radiation lapse & shift, horizons $r_\pm^{\mathrm{rad}}$, Vieta & harmonic barrier formulas, reality condition & formalization notes witnesses, extremum $r_0$, $(A \cap B) \cup (C \cap D)$, benchmarks, extremal RN |
| Sec. 2.1 (Figs. 1–2, radial profiles & limits), Sec. 4 | `Papers/arxiv-2510.07263/KiselevRadiationDynamics.lean` | Radial derivative, monotonicity & signs of $f_{\mathrm{rad}}$ and $v_{\mathrm{mod}}$, $r \to \infty$ saturation, interior halt radius $r_{\mathrm{halt}}$, $C \cap D$ singularity at $0^+$, dual-horizon Lorentzian chart |
| Sec. 2.2 (Eqs. (16), (18), (22)) | `Papers/arxiv-2510.07263/KiselevDust.lean` | Dust lapse & shift, horizons $r_\pm^{\mathrm{dust}}$, Vieta & ratio repairs, discriminant $\alpha$-intervals, extremum $r_0$, $(P \cap Q) \cup (R \cap S)$, benchmarks |
| Sec. 2.2 (Figs. 3–4, radial profiles & limits), Sec. 4 | `Papers/arxiv-2510.07263/KiselevDustDynamics.lean` | Radial derivative, monotonicity & signs of $f_{\mathrm{dust}}$ and $v_{\mathrm{mod}}$, $r \to \infty$ saturation, halt radius, $R \cap S$ blowup, radiation-vs-dust horizon-gap theorem, dual-horizon Lorentzian chart |
| Sec. 3 (Eqs. (25)–(26), Figs. 5–8), Sec. 4 | `Papers/arxiv-2510.07263/HawkingTemperature.lean` | Surface-gravity derivation $T_H = f'(r_+)/(4\pi)$, closed & single-fraction forms, extremal remnants, mass peaks & $3\times$ benchmark ratio, charge valley dip & $\alpha \to \infty$ limit |
| Sec. 3 (Eqs. (28)–(29), Figs. 9–16), Sec. 4 | `Papers/arxiv-2510.07263/BlackHoleEntropy.lean` | Bekenstein–Hawking entropy $S = \pi r_+^2$, $Q \to \sqrt{\alpha}$ radiation ($4\pi M^2$) vs dust limits, strict monotonicity in $(M, \alpha, |Q|)$, uncharged peaks & extremal bounds |

## Verification

Build and check axioms for the formalization from the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2510_07263'
```
