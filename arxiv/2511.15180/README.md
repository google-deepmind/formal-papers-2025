# Singularity Formation for the Supersonic Inward Wave of Compressible Euler Equations with Radial Symmetry (`arXiv:2511.15180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the characteristic formulation, homogeneous and weighted Riccati systems,
invariant domain construction, and finite-time singularity formation theorem for supersonic inward
waves ($u < -h < 0$) of the radially symmetric isentropic compressible Euler equations with
$\gamma$-law pressure ($p = K\rho^\gamma$, $\gamma \ge 3$, $m \ge 1$).

## Formalization Notes

The notes below record four local algebraic and parameter discrepancies identified while formalizing
Geng Chen, Faris A. El-Katri, Yanbo Hu, and Yannan Shen, *"Singularity formation for the
supersonic inward wave of compressible Euler equations with radial symmetry"*, `arXiv:2511.15180v1`
(`gamma3_Nov12.tex`, submitted November 19, 2025). Items 1, 2, 3b, and 4 arise only for $\gamma > 3$
(when $\gamma = 3$, the weight exponent $\frac{\gamma - 3}{2(\gamma - 1)}$ vanishes and
$\frac{2}{\gamma - 1} = 1$); item 3a (the denominator $2 m \overline{u}$ vs. $2 m \underline{u}$ in
`betaThresholdLower` / Eq. (3.4) and Eq. (3.21)) applies at $\gamma = 3$ as well as $\gamma > 3$.
Compiling Lean counterexamples on genuine carriers are provided in
`Papers/arxiv_2511_15180/ErrataCounterexamples.lean`.

### 1. Missing $\frac{2}{\gamma - 1}$ Factor in Initial Weighted Gradient Variables (Eq. (3.2))

- **Source location**: `arXiv:2511.15180v1`, `gamma3_Nov12.tex`, Section 3, Eq. (3.2) (lines 351–352).
- **Note**: Eq. (3.2) writes
  $$\tilde{\alpha}_0(r) = \bigg(u_0'(r) + h_0'(r) + \frac{m h_0(r) u_0(r)}{r[u_0(r)+h_0(r)]}\bigg) h_0(r)^{\frac{\gamma-3}{2(\gamma-1)}}, \quad \tilde{\beta}_0(r) = \bigg(u_0'(r) - h_0'(r) - \frac{m h_0(r) u_0(r)}{r[u_0(r)-h_0(r)]}\bigg) h_0(r)^{\frac{\gamma-3}{2(\gamma-1)}},$$
  omitting the coefficient $\frac{2}{\gamma - 1}$ on $h_0'(r)$ from the definitions of $(\alpha, \beta)$
  in Eq. (2.6) (lines 205–206) and $(\tilde{\alpha}, \tilde{\beta})$ in Eq. (2.13) (line 288).
  When $\gamma = 3$, $\frac{2}{\gamma - 1} = 1$ and the formulas coincide; when $\gamma > 3$ and
  $h_0'(r) \ne 0$, they differ.
- **Counterexample**: `Papers.arxiv_2511_15180.erratum1_initial_weighted_gradient_factor`
  (`ErrataCounterexamples.lean`) evaluates $\gamma = 5$, $m = 1$, $r = 1$, $h_0(x) = x$, and
  $u_0(x) = -3$, where $\tilde{\alpha}(1, 0) = 2$ while the literal Eq. (3.2) formula gives
  $\frac{5}{2}$.
- **Formalized statement**: `weightedAlphaAt` and `weightedBetaAt` (`InvariantRegion.lean`) use the
  exact definitions in Eqs. (2.6) and (2.13) with coefficient $\frac{2}{\gamma - 1}$ at all
  times $t \ge 0$.

### 2. Lower Sound-Speed Factor $e^{-1}\underline{h}$ vs. $\underline{h}$ in Thresholds (Eqs. (3.4), (3.5), (3.13), (3.16), (3.21))

- **Source location**: `arXiv:2511.15180v1`, `gamma3_Nov12.tex`, Section 3, Eqs. (3.4) (line 360),
  (3.5) (lines 368–372, together with the unnumbered display defining $\widetilde{T}$ immediately
  preceding Eq. (3.5)), (3.13) (line 478), (3.16) (line 513), and (3.21) (line 548).
- **Note**: The invariant region Eq. (3.8) (line 414) guarantees $e^{-1}\underline{h} <
  h(r, t) < \overline{h}$ on $\Omega_T$, allowing $h(r, t)$ to drop below $\underline{h}$. When
  $\gamma > 3$, the exponent $\frac{\gamma - 3}{2(\gamma - 1)}$ is strictly positive, so on
  $(e^{-1}\underline{h}, \overline{h})$ the sharp upper bound on $h(r, t)^{-\frac{\gamma - 3}{2(\gamma - 1)}}$
  is $(e^{-1}\underline{h})^{-\frac{\gamma - 3}{2(\gamma - 1)}} > \underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}}$.
  Using $\underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}}$ in Eqs. (3.4) and (3.5) does not
  control the region $e^{-1}\underline{h} < h(r, t) < \underline{h}$ in Eqs. (3.13), (3.16), and
  (3.21) for $\gamma > 3$.
- **Counterexample**: `Papers.arxiv_2511_15180.erratum2_lower_sound_speed_exponent_bound`
  (`ErrataCounterexamples.lean`) takes $\gamma = 5$, $\underline{h} = 1$, and $h = \frac{1}{2} \in
  (e^{-1}\underline{h}, \underline{h})$, showing $\underline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} = 1 < (1/2)^{-1/4} = h^{-\frac{\gamma - 3}{2(\gamma - 1)}}$.
- **Formalized statement**: `betaThresholdLower` and `maxExistenceTimeTilde` (`InvariantRegion.lean`)
  use $(e^{-1}\underline{h})^{\mp \frac{\gamma - 3}{2(\gamma - 1)}}$, which agrees identically with
  Eqs. (3.4) and (3.5) when $\gamma = 3$ and closes Eqs. (3.13), (3.16), and (3.21) for all
  $\gamma \ge 3$.

### 3. Denominator $2 m \overline{u}$ in Eqs. (3.4)/(3.21) and Weakly-Sonic Bound for $\gamma > 3$ in Eq. (3.24)

- **Source location**: `arXiv:2511.15180v1`, `gamma3_Nov12.tex`, Section 3, Eqs. (3.4) (line 360),
  (3.21) (line 550), and (3.24) (line 563).
- **Note**:
  1. In Eqs. (3.4) and (3.21), the threshold for $\overline{\beta}$ is written with denominator
     $2 m \underline{u}$ rather than $2 m \overline{u}$. Inside the invariant region
     $-(\underline{u} + \overline{h}) < u < -\overline{u}$, one has $-c_1 = -u + h > \overline{u}$
     and $\frac{-m c_1}{2 r c_2^2}(u^2 - h^2) = \frac{m c_1^2}{2 r (-c_2)} > \frac{m \overline{u}}{2 r_2}$,
     which can be strictly less than $\frac{m \underline{u}}{2 r_2}$ when $\underline{u} > \overline{u}$.
     This discrepancy applies for all $\gamma \ge 3$, including $\gamma = 3$.
  2. In Eq. (3.24), the algebraic rewrite $\frac{m c_1}{2 r c_2^2}(\frac{\gamma - 1}{2} u^2 - h^2)
     = \frac{m c_1^2}{2 r c_2}$ holds when $\gamma = 3$ (since $\frac{3 - 1}{2} = 1$), whereas for
     $\gamma > 3$ the term $\frac{\gamma - 1}{2} u^2 - h^2$ grows linearly with $\gamma$ and can
     make the bracket in Eq. (3.24) negative under Eq. (3.1) alone unless
     $\overline{h} \le \frac{1}{3(\gamma - 1)}\overline{u}$.
- **Counterexamples**: `Papers.arxiv_2511_15180.erratum3a_beta_threshold_denominator` (with
  $m = 1$, $r = r_2 = 2$, $\overline{u} = 4$, $\underline{u} = 10$, $u = -4$, $h = 1$) and
  `Papers.arxiv_2511_15180.erratum3b_gamma_above_three_bracket_sign` (with $m = 1$, $\gamma = 41$,
  $r = r_0 = 1$, $\overline{h} = 1$, $\overline{u} = 3$, $\underline{u} = \frac{31}{10}$,
  $u = -3$, $h = 1$, $\tilde{\alpha} = \alpha_* = \frac{41}{5}$) in `ErrataCounterexamples.lean`.
- **Formalized statement**: `betaThresholdLower` (`InvariantRegion.lean`) uses $2 m \overline{u}$ in
  the denominator (for all $\gamma \ge 3$, including $\gamma = 3$), and
  `invariantRegion_on_charLensOmega` (`InvariantDomain.lean`) includes the hypothesis
  `γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi`, which holds unconditionally at $\gamma = 3$ and
  closes Eq. (3.24) for all $\gamma > 3$.

### 4. Sound-Speed Weight Scaling in the Blowup Threshold (Eqs. (3.27) and (3.29))

- **Source location**: `arXiv:2511.15180v1`, `gamma3_Nov12.tex`, Section 3, Theorem 1, Eqs. (3.27)
  (line 598) and (3.29) (line 624).
- **Note**: Integrating Eq. (3.28),
  $\partial_1 \tilde{\beta}(r_*(t), t) < -\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} \tilde{\beta}^2(r_*(t), t)$,
  gives Eq. (3.29) (also written with $\beta_0(r_*)$ for $\tilde{\beta}_0(r_*)$):
  $$-\tilde{\beta}(r_*(t), t) > \frac{-\tilde{\beta}_0(r_*)}{1 + \tilde{\beta}_0(r_*)\,\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t}.$$
  The denominator vanishes at $t = \overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}} / (-\tilde{\beta}_0(r_*))$,
  which is $\le 1 / N(T, r_*)$ if and only if
  $\tilde{\beta}_0(r_*) \le -N(T, r_*)\,\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$. When
  $\gamma = 3$, $\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}} = 1$ and Eq. (3.27) is exact;
  when $\gamma > 3$ and $\overline{h} > 1$, omitting $\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$
  allows $1 + \tilde{\beta}_0(r_*)\,\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t > 0$ at
  $t = 1 / N(T, r_*)$.
- **Counterexample**: `Papers.arxiv_2511_15180.erratum4_blowup_threshold_gamma_above_three`
  (`ErrataCounterexamples.lean`) exhibits $\gamma = 5$, $\overline{h} = 16$, $r_1 = 2$,
  $r_* = \frac{5}{2}$, $\underline{u} = 4$, $\overline{\beta} = 1$, and $T = \frac{1}{1000}$,
  where $N(T, r_*) = 1000$ and $\tilde{\beta}_0(r_*) = -1000$ leaves the denominator equal to
  $\frac{1}{2} > 0$ at $t = 1 / N(T, r_*)$.
- **Formalized statement**: `finite_time_singularity_supersonic_inward_wave`
  (`SingularityFormation.lean`) states the sharp threshold
  $\tilde{\beta}(r_*, 0) \le -N(T, r_*)\,\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$ for all
  $\gamma \ge 3$, and `finite_time_singularity_gamma_three` provides the exact $\gamma = 3$
  specialization $\tilde{\beta}(r_*, 0) \le -N(T, r_*)$.

## Source & Attribution

- **Title**: *Singularity formation for the supersonic inward wave of compressible Euler equations with radial symmetry*
- **Author(s)**: Geng Chen, Faris A. El-Katri, Yanbo Hu, Yannan Shen
- **Copyright**: Copyright © 2025 Geng Chen, Faris A. El-Katri, Yanbo Hu, Yannan Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15180 (`arXiv:2511.15180v1`, staged TeX `gamma3_Nov12.tex`, submitted 2025-11-19); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Axiom footprint**: Every theorem and lemma in `Papers.arxiv_2511_15180` is proved completely
  without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical scope**: All compiled definitions, algebraic identities, characteristic ODE
  estimates, Lemma 2.1, simplified and weighted Riccati systems (Eqs. (2.12) and (2.14)), Lemma 1
  (invariant domain on $\Omega_T$), and Theorem 1 (finite-time gradient singularity formation) from
  Sections 1–3 of `arXiv:2511.15180v1` are formalized. Four local algebraic and parameter/scaling
  discrepancies—of which items 1, 2, 3b, and 4 arise only for $\gamma > 3$, while item 3a (the
  denominator $2 m \overline{u}$ vs. $2 m \underline{u}$ in `betaThresholdLower` / Eq. (3.4))
  applies at $\gamma = 3$ as well as $\gamma > 3$—are repaired in the formalized statements and
  accompanied by compiling counterexamples in `## Formalization Notes` and
  `Papers/arxiv_2511_15180/ErrataCounterexamples.lean`.

## Module Map

| Source section / statement | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1–§2 (Eqs. (1.1), (2.1)–(2.6), (2.15)–(2.18)) | `Papers/arxiv_2511_15180/Equations.lean` | `soundSpeedOfDensity`, `densityOfSoundSpeed`, `charSpeed1`, `charSpeed2`, `riemannW`, `riemannZ`, `charDeriv1`, `charDeriv2`, `gradAlpha`, `gradBeta`, `weightedAlpha`, `weightedBeta`, `IsSmoothRadialEulerSolutionOn`, `isRadialEulerSolution_of_isSmoothRadialEulerSolutionOn`, `charDeriv2_riemannW_eq`, `charDeriv1_riemannZ_eq`, `charDeriv1_h_eq`, `charDeriv1_u_eq`, `charDeriv1_charSpeed2_eq` |
| §2 (Lemma 2.1, Eqs. (2.7)–(2.14)) & §3 (Eq. (3.23)) | `Papers/arxiv_2511_15180/Riccati.lean` | `partialR`, `partialT`, `partial_tr_eq_partial_rt_of_contDiffOn`, `IsC2RadialEulerSolutionOn`, `charDeriv1_gradBeta_eq`, `charDeriv2_gradAlpha_eq`, `charDeriv1_gradBeta_simplified`, `charDeriv2_gradAlpha_simplified`, `charDeriv1_weightedBeta_eq`, `charDeriv2_weightedAlpha_eq`, `charDeriv2_dualWeightedAlpha_eq` |
| §3 (Eqs. (3.6)–(3.7), (3.10), (3.15), (3.16), (3.20)) | `Papers/arxiv_2511_15180/Characteristics.lean` | `IsCharCurve1On`, `IsCharCurve2On`, `charLensOmega`, `isCompact_charLensOmega`, `hasDerivAt_comp_char1`, `hasDerivAt_comp_char2`, `char1_mem_charLensOmega`, `char2_mem_charLensOmega`, `exists_char1_in_charLensOmega`, `exists_char2_in_charLensOmega`, `deriv_nonneg_at_upper_exit`, `deriv_nonpos_at_lower_exit`, `lower_bound_of_log_deriv_ge` |
| §3 (Eqs. (3.1)–(3.5), unnumbered displays for $\alpha_*, \alpha^*, \widetilde{T}$, Eqs. (3.8)–(3.9), (3.11)) | `Papers/arxiv_2511_15180/InvariantRegion.lean` | `alphaLowerStar`, `alphaUpperStar`, `betaThresholdLower`, `maxExistenceTimeTilde`, `IsSupersonicInwardInitialData`, `InInvariantRegion`, `InInvariantRegionClosure`, `inInvariantRegion_at_zero`, `char1_radial_lower_bound`, `exists_first_exit_in_charLensOmega` |
| §3 (Lemma 1 proof steps (1)–(3), (5): Eqs. (3.10)–(3.18)) | `Papers/arxiv_2511_15180/CharacteristicEstimates.lean` | `continuousOn_comp_curve`, `char1_exit_contradictions` |
| §3 (Lemma 1, proof step (4): Eqs. (3.19)–(3.26)) | `Papers/arxiv_2511_15180/InvariantDomain.lean` | `invariantRegion_on_charLensOmega` |
| §3 (Theorem 1, Eqs. (3.27)–(3.29), non-vacuity witness) | `Papers/arxiv_2511_15180/SingularityFormation.lean` | `blowupConstantN`, `char1_interior_mem_charLensOmega`, `riccati_blowup_lower_bound`, `riccati_blowup_along_char1`, `finite_time_singularity_supersonic_inward_wave`, `finite_time_singularity_gamma_three`, `exists_nonvacuous_supersonic_inward_regime` |
| §3 (Formalization Notes counterexamples) | `Papers/arxiv_2511_15180/ErrataCounterexamples.lean` | `erratum1_initial_weighted_gradient_factor`, `erratum2_lower_sound_speed_exponent_bound`, `erratum3a_beta_threshold_denominator`, `erratum3b_gamma_above_three_bracket_sign`, `erratum4_blowup_threshold_gamma_above_three` |
| Barrel export | `Papers/arxiv_2511_15180.lean` | Re-exports all modules above |
