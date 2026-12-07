# Lean 4 Formalization of `arXiv:2508.08562`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on small probabilities for spherical random fields at a critical regime*
- **Author(s)**: Marco Carfagnini
- **Copyright**: Copyright © 2025 Marco Carfagnini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08562 (`arXiv:2508.08562v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This package formalizes Marco Carfagnini's preprint *"A note on small probabilities for spherical random fields at a critical regime"* (`arXiv:2508.08562v1`, `Final_Paper.tex`) in Lean 4 (`v4.36.0`), together with four reusable mathematical foundation modules in `PaperLib/`.

During formalization, we found that **Assumption 2.2** (Eq. (2.11), `Final_Paper.tex:216-234`, and the $\alpha = 4$ conjecture Eq. (1.5) at `Final_Paper.tex:97-101`) is **incompatible** with the critical $\ell^{-4}$ angular power spectrum decay (Eq. (2.10)). Moreover, under the sound, non-vacuous hypotheses of an isotropic centered spherical Gaussian random field with critical $\ell^{-4}$ spectrum decay, the true critical small-ball exponent and Chung law of the iterated logarithm (LIL) degenerate to zero at the paper's proposed scales $\psi(r, \varepsilon) = r^2 / (\varepsilon^2 |\ln \varepsilon|^{-1})$ and $\phi(r) = \bigl(\frac{\ln|\ln r|}{r^2 |\ln r|}\bigr)^{1/2}$.

Consequently, we formalize **all** sound definitions, background lemmas, positive results (including Proposition 3.1(i), Proposition 3.3(i), Talagrand's small-ball and diameter bounds, and all Appendix lemmas), a joint non-vacuity witness for critical isotropic spherical Gaussian fields, and **formal standard-Lean-axiom refutations** of Assumption 2.2, Proposition 3.1(ii), Proposition 3.3(ii), and Theorem 2.4.

---

## Module Map

### `Papers/arxiv_2508_08562/` (Paper-Specific Formalization)

| Module | Summary |
|---|---|
| `Papers/arxiv_2508_08562.lean` | Root umbrella re-exporting all 16 leaf modules in `namespace Papers.arxiv_2508_08562`. |
| `Defs.lean` | Unit 2-sphere `Sphere2`, $\mathrm{SO}(3)$ action, geodesic distance `geodesicDist` and balls, `ballSup` ($M_r(x)$), rate functions `rho`, `phi`, `psi`, canonical metric `canonicalMetric` ($d_T$), `IsotropicSphericalGaussianField`, `HasCriticalPowerSpectrum`, `HasCriticalStrongLocalNondeterminism`, `CriticalSphericalFieldAssumption`, and canonical metric equivalence `canonicalMetric_equiv_rho` (`[MXL, Lemma 4]`). |
| `DomainCounterexamples.lean` | Non-totalized counterexamples to unrestricted $\varepsilon \in (0, 1)$ in Proposition 3.1(i) under all standing hypotheses (`critical_ballSup_prob_lt_one`, `psi_pos_of_mem_Ioo`, `counterexample_prop_weak_SD_Ioo_of_critical`, `counterexample_prop_weak_SD_exists_critical_space_Ioo`) and unrestricted $r > 0$ in Theorem 2.4 (`counterexample_thm_main_new_unrestricted_radius`, `counterexample_thm_main_new_unrestricted_radius_of_critical`). |
| `MetricGeometry.lean` | Compact metric space structure on `CanonicalMetricBall P T x r` under $d_T$, doubling property `psi_doubling_bounds`, and $\rho$-ball volume covering bound `exists_canonicalMetric_covering_bound`. |
| `LocalChartEntropy.lean` | North-pole chart `northChart`, $\mathrm{SO}(3)$ local chart `exists_sphere2_local_chart`, Chung scale sequence `chungSeqRadius`, and Lambert–Dudley entropy integral estimates `dudley_entropy_integral_crit_bound`, `dudley_bound_le_half_inv_phi`. |
| `TalagrandSmallBall.lean` | Full proofs of Talagrand's small-ball lower bound (`lemma_talagrand_smallBall`, `[T, Lemma 2.1]`) and chaining diameter tail bound (`lemma_talagrand_diameter`, `[T, Lemma 2.2]`). |
| `SmallBall.lean` | Repaired Proposition 3.1(i) small-ball lower bound (`prop_weak_SD_part_i`) and two-point conditional variance refutations of Assumption 2.2 (`not_hasCriticalStrongLocalNondeterminism_of_spectrum_le`, `not_hasCriticalStrongLocalNondeterminism`, `not_criticalSphericalFieldAssumption`). |
| `SphericalHarmonics.lean` | Orthonormal real spherical harmonics `realSphericalHarmonic` on $(\mathbb{S}^2, \mu_{\mathbb{S}^2})$, addition formula (`sphericalHarmonic_addition`, Eq. (2.5)), duplication formula (`legendre_kernel_duplication`, Eq. (2.6)), and tangent-frame Legendre derivative orthogonality (`integral_legendrePoly_mul_deriv_legendrePoly`, `integral_deriv_legendrePoly_mul_deriv_legendrePoly`). |
| `KernelIntegrals.lean` | Continuous kernel integrals `sphericalKernelIntegral` against $T$ via Riemann-sum approximation on spherical partitions, zero mean, covariance, and joint Gaussianity (`isGaussianProcess_fieldOrKernel`). |
| `HarmonicProjection.lean` | Spherical harmonic layer projections `sphericalLayerProj` ($T_\ell$) and tangent-gradient projections `tangentGradProj`, $L^2(\mathbb{P})$ series convergence (`tendsto_l2_sum_sphericalLayerProj`), and mutual independence across degrees $\ell$ (`iIndepFun_sphericalLayerProj_and_tangentGradProj`). |
| `CriticalFieldWitness.lean` | Explicit sample-continuous Karhunen–Loève construction `criticalWitnessField` on `CriticalFieldOmega` with $C_\ell = \ell^{-4}$ ($\ell \ge 1$), proving `exists_critical_isotropicSphericalGaussianField`. |
| `GradientSmallBall.lean` | Super-exponential scale sequences `lilL`, `lilR`, tangent-gradient partial sums `gradPartial`, and Borel–Cantelli recurrence `ae_frequently_grad_small`. |
| `RemainderField.lean` | First-order Taylor remainder field `remField` and its sharp $L^2(\mathbb{P})$ increment bound `remField_l2_increment_le`. |
| `WeakChungLIL.lean` | Dudley entropy tail bound for `remField`, almost-sure frequent smallness (`ae_frequently_phi_mul_ballSup_lt`), junk-free `EReal` and cobounded real limit $\liminf_{r \to 0^+} \phi(r) M_r(x) = 0$ (`ae_liminf_phi_mul_ballSup_eq_zero`), Proposition 3.3(i) in `EReal` (`prop_weak_Chung_part_i`, `prop_weak_Chung_part_i_of_smallBall`), and refutations of Proposition 3.3(ii) (`not_prop_weak_Chung_part_ii`, `not_prop_weak_Chung_part_ii_eventually`) and Theorem 2.4's Chung LIL (`not_thm_main_new_chung_lil`, `not_thm_main_new_chung_lil_forall`). |
| `Appendix.lean` | Section 5 (Appendix): Lambert $W$ branch properties (`lambert_branch_properties`), three-root classification (`lambert_eqn_three_solutions`, `rho_lambertTheta_eq`), asymptotics (`lambertTheta_asymptotics`, `lambertThetaSmall_sq_asymp_one`, `not_lambertThetaSmall_four_asymp`), Legendre estimate (`lemma_taylor_expansion_Pl`, `lemma_taylor_expansion_Pl_nonneg`, counterexamples), and logarithmic integral bound (`lemma_integral_bound_repaired`, counterexamples). |
| `DyadicChartMidpoint.lean` | Great-circle and local chart midpoint variance bounds (`chart_midpoint_var_le`), local chart ball coverage (`closedGeodesicBall_subset_chart`), Šidák product inequality for linear Gaussian families (`sidak_linear_gaussian_fintype`), and dyadic sum bounds. |
| `MainTheorem.lean` | 2D dyadic Faber–Schauder small-ball lower bounds (`smallBall_lower_bound_no_log_small_radius`, `smallBall_lower_bound_no_log`), zero small-deviation limit (`tendsto_small_deviation_rate_eq_zero`), refutations of Proposition 3.1(ii) (`not_prop_weak_SD_part_ii`) and Theorem 2.4 (`not_thm_main_new_small_deviations`), and divergence of Section 4's ratio $s_n / r_n \to +\infty$ (`tendsto_sec4Radius_div_chungSeqRadius_atTop`, `not_bounded_sec4Radius_div_chungSeqRadius`). |

### `PaperLib/` (Reusable Paper-Independent Foundations)

| Module | Summary |
|---|---|
| `PaperLib/Analysis/SpecialFunctions/LambertQuadratic.lean` | Real branches $W_0, W_{-1}$ of Lambert $W$, solutions $\theta_1(\varepsilon) < e^{-1/2} < \theta_2(\varepsilon) < 1 < \theta_3(\varepsilon)$ of $\theta^2 |\ln \theta| = \varepsilon^2$, asymptotics, and weighted logarithmic integral bounds on $(0, a_0]$. |
| `PaperLib/Analysis/SpecialFunctions/LegendrePoly.lean` | Derivative, Sturm–Liouville energy, trigonometric small-angle, and critical $\ell^{-4}$ series bounds (`Polynomial.abs_legendre_eval_lt_one`, `Polynomial.abs_deriv_legendre_eval_le`, `Polynomial.abs_secondDeriv_legendre_eval_le`, `Polynomial.one_sub_legendre_cos_le`, `Polynomial.one_sub_legendre_cos_ge`, `Polynomial.exists_legendre_crit_series_asymp`) for canonical `Polynomial.legendre` from `PaperLib/Analysis/SpecialFunctions/SphericalHarmonics/Legendre.lean`. |
| `PaperLib/Probability/Concentration/AndersonSidak.lean` | 1D Gaussian unimodality, 1D Brunn–Minkowski and $d$-dimensional Prékopa–Leindler inequalities, Anderson's inequality for centered Gaussians and countable Gaussian processes, and Šidák's rectangular correlation inequality. |
| `PaperLib/Probability/Concentration/GaussianSmallBall.lean` | Talagrand's small-ball lower bound from dyadic covering envelopes via conditional Gaussian comparison and Šidák's inequality. |

---

## Source Correspondence

| Source Item (`Final_Paper.tex`) | Lean 4 Declaration(s) | Status |
|---|---|---|
| Eq. (2.1) (L137–139) | `canonicalMetric`, `canonicalMetric_def` (`Defs.lean`) | Formalized |
| Lemma 2.1 (Eqs. (2.2)–(2.4), L144–158) | `lemma_talagrand_smallBall`, `lemma_talagrand_diameter` (`TalagrandSmallBall.lean`) | Proved from Mathlib |
| Eqs. (2.5)–(2.6) (L187–196) | `sphericalHarmonic_addition`, `legendre_kernel_duplication` (`SphericalHarmonics.lean`) | Proved from Mathlib |
| Field expansion Eqs. (2.7)–(2.8) (L200–206) | `IsotropicSphericalGaussianField`, `tendsto_l2_sum_sphericalLayerProj`, `iIndepFun_sphericalLayerProj` (`Defs.lean`, `HarmonicProjection.lean`) | Formalized |
| Assumption 2.2 (Eqs. (2.10)–(2.12), L216–234) | `HasCriticalPowerSpectrum`, `HasCriticalStrongLocalNondeterminism`, `rho`, `CriticalSphericalFieldAssumption`; `not_hasCriticalStrongLocalNondeterminism`, `not_criticalSphericalFieldAssumption` (`Defs.lean`, `SmallBall.lean`) | **Refuted** + non-vacuity witness (`CriticalFieldWitness.lean`) |
| `[MXL, Lemma 4]` (L238–242) | `canonicalMetric_equiv_rho` (`Defs.lean`) | Proved |
| Notation 2.3 (Eq. (2.13), L255–264) | `closedGeodesicBall`, `ballSup`, `phi` (`Defs.lean`) | Formalized |
| Theorem 2.4 (Eqs. (2.14)–(2.15), L267–275) | `not_thm_main_new_chung_lil`, `not_thm_main_new_chung_lil_forall` (`WeakChungLIL.lean`); `not_thm_main_new_small_deviations` (`MainTheorem.lean`); `counterexample_thm_main_new_unrestricted_radius`, `counterexample_thm_main_new_unrestricted_radius_of_critical` (`DomainCounterexamples.lean`) | **Refuted** + sharp zero limits proved |
| Eq. (3.1) (L288–290) | `psi`, `psi_def` (`Defs.lean`) | Formalized |
| Proposition 3.1(i) (Eq. (3.2), L292–299) | `prop_weak_SD_part_i` (`SmallBall.lean`); `critical_ballSup_prob_lt_one`, `psi_pos_of_mem_Ioo`, `counterexample_prop_weak_SD_Ioo_of_critical`, `counterexample_prop_weak_SD_exists_critical_space_Ioo` (`DomainCounterexamples.lean`) | Repaired & proved |
| Proposition 3.1(ii) (Eq. (3.3), L301–306) | `not_prop_weak_SD_part_ii` (`MainTheorem.lean`) | **Refuted** |
| Proposition 3.3(i) (Eq. (3.4), L405–413) | `ae_frequently_phi_mul_ballSup_lt`, `ae_liminf_phi_mul_ballSup_eq_zero`, `prop_weak_Chung_part_i_of_smallBall`, `prop_weak_Chung_part_i` (`WeakChungLIL.lean`) | Proved (with repaired proof) |
| Proposition 3.3(ii) (Eq. (3.5), L415–419) | `not_prop_weak_Chung_part_ii`, `not_prop_weak_Chung_part_ii_eventually` (`WeakChungLIL.lean`) | **Refuted** |
| Section 4 radius ratio $s_n / r_n$ (L629–652) | `sec4Radius`, `tendsto_sec4Radius_div_chungSeqRadius_atTop`, `not_bounded_sec4Radius_div_chungSeqRadius` (`MainTheorem.lean`) | Disproved boundedness |
| Section 5.1 (Eqs. (5.1)–(5.2), L665–681) | `lambert_branch_properties` (`Appendix.lean`) | Proved |
| Lemma 5.1 (Eqs. (5.3)–(5.5), L685–711) | `lambert_eqn_three_solutions`, `rho_lambertTheta_eq`, `lambertTheta_asymptotics`, `lambertThetaSmall_sq_asymp_one`, `not_lambertThetaSmall_four_asymp` (`Appendix.lean`) | Proved + L332 factor-4 repair |
| Lemma 5.2 (Eq. (5.6), L716–721) | `lemma_taylor_expansion_Pl`, `lemma_taylor_expansion_Pl_nonneg`, counterexamples (`Appendix.lean`) | Repaired & proved |
| Lemma 5.3 (Eq. (5.7), L723–728) | `lemma_integral_bound_repaired`, counterexamples (`Appendix.lean`) | Repaired & proved |

---

## Formalization Notes

Below are the detailed mathematical analyses, counterexamples, negations, and sharp repairs identified in `Final_Paper.tex` (`arXiv:2508.08562v1`). All formalizations and negations below are proved with zero `sorry`s under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and under all standing hypotheses of the paper (shown jointly non-vacuous by `Papers.arxiv_2508_08562.exists_critical_isotropicSphericalGaussianField` in `Papers/arxiv_2508_08562/CriticalFieldWitness.lean`). No further downstream results depend on the negated statements (Theorem 2.4 is the final theorem of the paper; Section 4 consists of its proof, whose key step $s_n / r_n$ boundedness at `Final_Paper.tex:651` is also formally disproved by `Papers.arxiv_2508_08562.tendsto_sec4Radius_div_chungSeqRadius_atTop` and `Papers.arxiv_2508_08562.not_bounded_sec4Radius_div_chungSeqRadius`).

### 1. Incompatibility of Critical Power Spectrum Decay and Strong Local Nondeterminism (Assumption 2.2, `Final_Paper.tex:216-234`, and `[MXL]` Conjecture Eq. (1.5), `Final_Paper.tex:97-101`)

- **Source statement (`Final_Paper.tex:216-234`)**: Assumption 2.2 posits a centered isotropic spherical Gaussian random field $\{T(x),\, x \in \mathbb{S}^2\}$ whose angular power spectrum satisfies Eq. (2.10),
  $$C_\ell = G(\ell)\ell^{-4} > 0, \qquad c^{-1} \le G(\ell) \le c \quad (\ell = 1, 2, \dots)$$
  for some $c \ge 1$ (`HasCriticalPowerSpectrum C`), **and** simultaneously satisfies the strong local nondeterminism lower bound Eq. (2.11) (also stated as the $\alpha = 4$ conjecture Eq. (1.5) of Lan–Marinucci–Xiao at `Final_Paper.tex:97-101`): there exist $c_2 > 0$ and $\varepsilon_0 > 0$ such that for all $n \ge 1$ and $x_0, \dots, x_n \in \mathbb{S}^2$ with $\min_{1 \le k \le n} d_{\mathbb{S}^2}(x_0, x_k) \le \varepsilon_0$,
  $$\mathrm{Var}\bigl(T(x_0) \mid T(x_1), \dots, T(x_n)\bigr) \ge c_2 \min_{1 \le k \le n} \rho\bigl(d_{\mathbb{S}^2}(x_0, x_k)\bigr)^2, \qquad \rho(t) = t\sqrt{|\ln t|}.$$
- **Mathematical analysis**: For any isotropic spherical Gaussian field with $C_\ell \le c \ell^{-4}$ ($\ell \ge 1$), take $n = 2$, $x_0 = (0, 0, 1)$, and $x_1 = (\sin\delta, 0, \cos\delta)$, $x_2 = (-\sin\delta, 0, \cos\delta)$ at geodesic distance $\delta \in (0, \varepsilon_0)$ from $x_0$. By the spherical harmonic addition formula (Eq. (2.5)),
  $$\mathrm{Var}\bigl(T(x_0) \mid T(x_1), T(x_2)\bigr) \le \mathbb{E}\Bigl[\Bigl(T(x_0) - \frac{T(x_1) + T(x_2)}{2}\Bigr)^2\Bigr] = \sum_{\ell=1}^\infty C_\ell \frac{2\ell+1}{4\pi}\Bigl(\frac{3}{2} - 2P_\ell(\cos\delta) + \frac{1}{2}P_\ell(\cos 2\delta)\Bigr).$$
  Because $P_\ell(1 - u) = 1 - \frac{\ell(\ell+1)}{2}u + O(\ell^4 u^2)$ cancels the $O(\delta^2)$ linear term in $\frac{3}{2} - 2P_\ell(\cos\delta) + \frac{1}{2}P_\ell(\cos 2\delta)$, splitting the sum at $N = \lfloor \delta^{-1} \rfloor$ yields
  $$\mathrm{Var}\bigl(T(x_0) \mid T(x_1), T(x_2)\bigr) \le 19 c \, \delta^2,$$
  which contradicts $c_2 \delta^2 |\ln \delta|$ once $\delta < \exp(-(20c/c_2 + 1))$. Heuristically, at $\alpha = 4$ the field is $C^1$-smooth in $L^2(\mathbb{P})$, so symmetric two-point interpolation cancels the first derivative and leaves a $C^2$-scale residual $O(\delta^2)$ rather than $\delta^2 |\ln \delta|$.
- **Formal Lean declarations**:
  - `Papers.arxiv_2508_08562.not_hasCriticalStrongLocalNondeterminism_of_spectrum_le` (`Papers/arxiv_2508_08562/SmallBall.lean`): negates `HasCriticalStrongLocalNondeterminism P T` under the upper bound $C_\ell \le c\ell^{-4}$ alone.
  - `Papers.arxiv_2508_08562.not_hasCriticalStrongLocalNondeterminism` (`Papers/arxiv_2508_08562/SmallBall.lean`): negates `HasCriticalStrongLocalNondeterminism P T` under `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`.
  - `Papers.arxiv_2508_08562.not_criticalSphericalFieldAssumption` (`Papers/arxiv_2508_08562/SmallBall.lean`): proves `¬ CriticalSphericalFieldAssumption P T C` for every probability space $(\Omega, P)$, field $T$, and spectrum $C$.
  - `Papers.arxiv_2508_08562.exists_critical_isotropicSphericalGaussianField` (`Papers/arxiv_2508_08562/CriticalFieldWitness.lean`): proves that the standing hypotheses `IsotropicSphericalGaussianField P T C ∧ HasCriticalPowerSpectrum C` are non-vacuous by constructing an explicit sample-continuous Karhunen–Loève Gaussian field with $C_\ell = \ell^{-4}$ ($\ell \ge 1$).

### 2. Degeneration of Small-Deviation Rate and Chung LIL Constant (Theorem 2.4, `Final_Paper.tex:267-275`; Proposition 3.1(ii), `Final_Paper.tex:301-306`; Proposition 3.3(ii), `Final_Paper.tex:415-419`)

- **Source statements (`arXiv:2508.08562v1`)**:
  - **Proposition 3.1(ii)** (Eq. (3.3), `Final_Paper.tex:301-306`): claims an upper bound $\mathbb{P}(M_r(x) < \varepsilon) \le \exp(-A_2 \psi(r, \varepsilon))$ with $A_2 > 0$ and $\psi(r, \varepsilon) = r^2 / (\varepsilon^2 |\ln \varepsilon|^{-1})$ (Eq. (3.1)).
  - **Proposition 3.3(ii)** (Eq. (3.5), `Final_Paper.tex:415-419`; note that in `Final_Paper.tex`, Eq. (3.4) in Proposition 3.3(i) and Eq. (3.5) in Proposition 3.3(ii) were inadvertently given the same TeX label): claims $p := \liminf_{r \to 0} \phi(r) M_r(x) \ge \sqrt{A_2} > 0$ a.s., where $\phi(r) = \bigl(\frac{\ln|\ln r|}{r^2 |\ln r|}\bigr)^{1/2}$ (Eq. (2.13)).
  - **Theorem 2.4** (Eqs. (2.14) and (2.15), `Final_Paper.tex:267-275`): claims there exists $p > 0$ such that $\liminf_{r \to 0} \phi(r) M_r(x) = p$ a.s. (Eq. (2.14)) and $\lim_{\varepsilon \to 0} -\varepsilon^2 |\ln \varepsilon|^{-1} \ln \mathbb{P}(M_r(x) < \varepsilon) = r^2 p^2$ (Eq. (2.15)).
- **Mathematical analysis**:
  1. **Vacuous assumption**: Each statement assumes Assumption 2.2 (Eq. (2.11)), which cannot hold on any isotropic spherical Gaussian field (`not_criticalSphericalFieldAssumption`).
  2. **True critical behavior without Eq. (2.11)**: Under the sound, non-vacuous hypotheses `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`, the logarithmic factor $|\ln \varepsilon|$ in the small-ball exponent and $|\ln r|$ in Chung's LIL are removed:
     - **2D Faber–Schauder small-ball lower bound**: Using local charts on $\mathbb{S}^2$, the $O(\delta^2)$ great-circle midpoint variance bound (`chart_midpoint_var_le`), a 2D dyadic hierarchical reconstruction, and Šidák's inequality (`sidak_linear_gaussian_fintype`), we prove that for every $x \in \mathbb{S}^2$ and every $r > 0$, there exist $A > 0$, $B > 0$, and $\varepsilon_1 \in (0, 1/2)$ such that
       $$\mathbb{P}(M_r(x) < \varepsilon) \ge \exp\bigl(-A / \varepsilon^2 - B |\ln \varepsilon|\bigr) \qquad \forall \varepsilon \in (0, \varepsilon_1).$$
       Dividing by $\varepsilon^2 |\ln \varepsilon|^{-1}$ yields
       $$\lim_{\varepsilon \to 0^+} -\varepsilon^2 |\ln \varepsilon|^{-1} \ln \mathbb{P}(M_r(x) < \varepsilon) = 0,$$
       directly refuting both Proposition 3.1(ii) (Eq. (3.3)) and the small-deviation claim of Theorem 2.4 (Eq. (2.15)) for every fixed $x \in \mathbb{S}^2$ and $r > 0$.
     - **Tangent-gradient decomposition for Chung's LIL**: Decomposing $T(y) - T(x) = \langle y, \nabla_S T(x) \rangle + R_m(y)$ along super-exponential scales $L_m = 2^{(m+2)^{3(m+2)}}$, $r_m = e^{-m} L_m^{-1}$, the 2D gradient $\nabla_S T(x)$ has variance $O(\ln L_m) = O(m^3 \ln m)$ while $\phi(r_m) r_m = \sqrt{\ln|\ln r_m| / |\ln r_m|} \asymp m^{-3/2} (\ln m)^{-1/2}$, so block-independent Borel–Cantelli forces $\liminf_{m \to \infty} \phi(r_m) r_m \|\nabla_S T(x)\| = 0$ a.s., while the $L^2(\mathbb{P})$ remainder bound `remField_l2_increment_le` combined with Dudley's entropy integral (`lemma_talagrand_diameter`) forces $\sup_{y \in B_{r_m}(x)} \phi(r_m) |R_m(y)| \to 0$ a.s., yielding frequent smallness (`ae_frequently_phi_mul_ballSup_lt`) and the junk-free `EReal` limit (together with `Filter.IsCoboundedUnder (· ≥ ·)` and the real `liminf`) in `ae_liminf_phi_mul_ballSup_eq_zero`:
       $$\liminf_{r \to 0^+} \phi(r) M_r(x) = 0 \quad \text{a.s.},$$
       directly refuting both Proposition 3.3(ii) (Eq. (3.5)) and the Chung LIL claim of Theorem 2.4 (Eq. (2.14)).
- **Formal Lean declarations**:
  - `Papers.arxiv_2508_08562.smallBall_lower_bound_no_log_small_radius` and `Papers.arxiv_2508_08562.smallBall_lower_bound_no_log` (`Papers/arxiv_2508_08562/MainTheorem.lean`).
  - `Papers.arxiv_2508_08562.tendsto_small_deviation_rate_eq_zero` (`Papers/arxiv_2508_08562/MainTheorem.lean`).
  - `Papers.arxiv_2508_08562.not_prop_weak_SD_part_ii` and `Papers.arxiv_2508_08562.not_thm_main_new_small_deviations` (`Papers/arxiv_2508_08562/MainTheorem.lean`).
  - `Papers.arxiv_2508_08562.ae_frequently_phi_mul_ballSup_lt` and `Papers.arxiv_2508_08562.ae_liminf_phi_mul_ballSup_eq_zero` (`Papers/arxiv_2508_08562/WeakChungLIL.lean`).
  - `Papers.arxiv_2508_08562.not_prop_weak_Chung_part_ii` (in `EReal` `liminf`), `Papers.arxiv_2508_08562.not_prop_weak_Chung_part_ii_eventually`, `Papers.arxiv_2508_08562.not_thm_main_new_chung_lil`, and `Papers.arxiv_2508_08562.not_thm_main_new_chung_lil_forall` (`Papers/arxiv_2508_08562/WeakChungLIL.lean`).

### 3. Unrestricted Scale $\varepsilon > 0$ in Proposition 3.1(i) (`Final_Paper.tex:295-298`) and Unrestricted Radius $r > 0$ in Theorem 2.4 (`Final_Paper.tex:267-274`)

- **Source statements**:
  1. Proposition 3.1(i) (Eq. (3.2), `Final_Paper.tex:295-298`) asserts $\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A_1 \psi(r, \varepsilon))$ `"for all \varepsilon > 0 and r > \varepsilon"` without an upper threshold $\varepsilon < \varepsilon_0 < 1$. Even on the non-totalized interval $\varepsilon \in (0, 1)$ where $\psi(r, \varepsilon) > 0$ (`psi_pos_of_mem_Ioo`), for any field satisfying all standing hypotheses (`IsotropicSphericalGaussianField` and `HasCriticalPowerSpectrum`, witnessed non-vacuously via `exists_critical_isotropicSphericalGaussianField`), taking $r = 2$ and sending $\varepsilon \to 1^-$ drives $\psi(2, \varepsilon) \to 0$ and $\exp(-A_1 \psi(2, \varepsilon)) \to 1$, whereas $\mathbb{P}(M_2(x) < \varepsilon) \le \mathbb{P}(M_2(x) < 1) < 1$ (`critical_ballSup_prob_lt_one`).
  2. Theorem 2.4 (Eq. (2.15), `Final_Paper.tex:267-274`) quantifies over all $r > 0$ without upper bound. Because $\mathrm{diam}(\mathbb{S}^2) = \pi$, $B_r(x) = \mathbb{S}^2$ and $M_r(x) = M_{2\pi}(x)$ are constant for all $r > \pi$, so the limit $-\varepsilon^2 |\ln \varepsilon|^{-1} \ln \mathbb{P}(M_r(x) < \varepsilon)$ cannot equal $r^2 p^2$ for all $r > 0$ when $p > 0$.
- **Formal counterexamples & repair**:
  - Counterexamples: `critical_ballSup_prob_lt_one`, `psi_pos_of_mem_Ioo`, `counterexample_prop_weak_SD_Ioo_of_critical`, `counterexample_prop_weak_SD_exists_critical_space_Ioo`, `counterexample_thm_main_new_unrestricted_radius`, and `counterexample_thm_main_new_unrestricted_radius_of_critical` in `Papers/arxiv_2508_08562/DomainCounterexamples.lean`.
  - Sharp repair: `prop_weak_SD_part_i` (`Papers/arxiv_2508_08562/SmallBall.lean`) establishes Proposition 3.1(i) on $0 < \varepsilon < \min(r, \varepsilon_0)$ for $\varepsilon_0 \in (0, 1/2)$ (and `smallBall_lower_bound_no_log` holds for all $r > 0$ and $\varepsilon \in (0, \varepsilon_1)$ with $\varepsilon_1 \in (0, 1/2)$).

### 4. Proof Steps in Proposition 3.3(i) (`Final_Paper.tex:486` and `Final_Paper.tex:506`)

- **Source statements**:
  1. At `Final_Paper.tex:486`, the proof writes $c r_n^2 (\ln d_n + e^{-2n}) \le c r_n^2 \ln d_n$, dropping the strictly positive term $e^{-2n} > 0$. Since $d_n = \lfloor e^{n^2} \rfloor \le e^{n^2}$, one instead has $\ln d_n + e^{-2n} \le n^2 + 1 \le (n+1)^2$, so the $O(n^2 r_n^2)$ bound still suffices for the subsequent exponential decay.
  2. At `Final_Paper.tex:500-506`, changing variables via $t = \frac{\varepsilon^2}{r_n^2}|\ln \varepsilon|^{-1}$ maps $\varepsilon \in (0, D)$ to $t \in \bigl(0, \frac{D^2}{2 r_n^2} |\ln D|^{-1}\bigr)$ (not $c n |\ln(c r_n \sqrt{n})|$) and yields a factor $r_n^2$ from $d\varepsilon$, whereas line 506 (Eq. (3.8)) writes $r_n \int_0^{c n |\ln(c r_n \sqrt{n})|} \sqrt{\frac{|\ln t|}{2t}}\,dt \le c_2 \sqrt{\frac{r_n^2}{n^3} \ln n}$, whose integral grows with $n$ rather than decaying like $n^{-3/2} \sqrt{\ln n}$.
- **Formal repair**: Proposition 3.3(i) (Eq. (3.4), $p \le 2\sqrt{A_1}$ a.s.) holds and is proved unconditionally via `ae_liminf_phi_mul_ballSup_eq_zero` in `Papers/arxiv_2508_08562/WeakChungLIL.lean` (`prop_weak_Chung_part_i_of_smallBall`, `prop_weak_Chung_part_i`).

### 5. Divergence of $s_n / r_n$ in Section 4 (`Final_Paper.tex:629-652`)

- **Source statement**: In Section 4 (`Final_Paper.tex:629-651`), with $r_n = e^{-n} \lfloor e^{n^2} \rfloor^{-1}$ and $s_n = \exp(-|\ln r_n|^{1/4})$, line 651 asserts: *"Note that as $n \to \infty$, the sequence $\frac{s_n}{r_n}$ stays bounded"*.
- **Mathematical analysis**: Since $e^{n^2 - 1} \le \lfloor e^{n^2} \rfloor \le e^{n^2}$ for $n \ge 2$, we have $|\ln r_n| \le n + n^2 \le n^4$, so $|\ln r_n|^{1/4} \le n$ and $s_n \ge e^{-n}$, whereas $r_n \le 2 e^{-n - n^2}$. Hence
  $$\frac{s_n}{r_n} \ge \frac{1}{2} e^{n^2} \longrightarrow +\infty \quad \text{as } n \to \infty.$$
- **Formal Lean proof**: `Papers.arxiv_2508_08562.tendsto_sec4Radius_div_chungSeqRadius_atTop` and `Papers.arxiv_2508_08562.not_bounded_sec4Radius_div_chungSeqRadius` in `Papers/arxiv_2508_08562/MainTheorem.lean`.

### 6. Leading Constant in the Small-Ball Lambert Asymptotic (`Final_Paper.tex:332` vs. Lemma 5.1, `Final_Paper.tex:693`)

- **Source statement**: Lemma 5.1 (Eq. (5.4), `Final_Paper.tex:693`) states $\theta_1(\varepsilon)^2 = 2\varepsilon^2 |\ln(2\varepsilon^2)|^{-1} + o(\varepsilon^2 |\ln \varepsilon|^{-1})$, which holds. When invoking Lemma 5.1 in the proof of Proposition 3.1(i) at `Final_Paper.tex:332`, the text writes $\theta_1(\varepsilon)^2 = 4\varepsilon^2 |\ln \varepsilon|^{-1} + o(\varepsilon^2 |\ln \varepsilon|^{-1})$.
- **Mathematical analysis**: Because $|\ln(2\varepsilon^2)| = 2|\ln \varepsilon| - \ln 2 \sim 2|\ln \varepsilon|$ as $\varepsilon \to 0^+$, dividing $2\varepsilon^2$ by $|\ln(2\varepsilon^2)|$ yields $\varepsilon^2 |\ln \varepsilon|^{-1} + o(\varepsilon^2 |\ln \varepsilon|^{-1})$ (leading constant $1$, not $4$).
- **Formal Lean proofs**: `lambertTheta_asymptotics`, `lambertThetaSmall_sq_asymp_one`, and `not_lambertThetaSmall_four_asymp` in `Papers/arxiv_2508_08562/Appendix.lean`.

### 7. Missing Boundary Hypotheses in Lemma 5.2 (`Final_Paper.tex:716-721`)

- **Source statement**: Lemma 5.2 (Eq. (5.6), `Final_Paper.tex:716-721`) states that there exists $c > 0$ such that for all sufficiently small $\theta$,
  $$0 < 1 - P_\ell(\cos \theta) \le c(\ell^2 \theta^2 + \ell^4 \theta^4)$$
  without restricting $\ell \ge 1$ or $\theta \notin 2\pi\mathbb{Z}$. For $\ell = 0$ ($P_0 \equiv 1$) or $\theta = 0$ ($\cos 0 = 1$), $1 - P_\ell(\cos \theta) = 0$.
- **Formal counterexamples & repair**: `counterexample_lemma_taylor_expansion_Pl_deg_zero`, `counterexample_lemma_taylor_expansion_Pl_at_zero`, `not_exists_delta_lemma_taylor_expansion_Pl`, `lemma_taylor_expansion_Pl_nonneg`, and `lemma_taylor_expansion_Pl` (with explicit constant $c = 1$ for all $\ell \ge 1$ and $\theta \in (0, \pi)$) in `Papers/arxiv_2508_08562/Appendix.lean`.

### 8. Non-Uniformity Near $a = 1$ in Lemma 5.3 (`Final_Paper.tex:723-728`)

- **Source statement**: Lemma 5.3 (Eq. (5.7), `Final_Paper.tex:723-728`) states that for any $p < 1$ there exists $c_p$ such that for all $0 < a < 1$,
  $$\int_0^a u^{-p}\sqrt{-\ln u}\,du \le c_p a^{1-p}\sqrt{-\ln a}.$$
- **Mathematical analysis**: As $a \to 1^-$, the right-hand side vanishes ($a^{1-p}\sqrt{-\ln a} \to 0$) while the left-hand side converges to the strictly positive integral $\int_0^1 u^{-p}\sqrt{-\ln u}\,du > 0$, so no finite constant $c_p$ works uniformly on $(0, 1)$. Restricting to $a \in (0, a_0]$ for any fixed $a_0 \in (0, 1)$ repairs the inequality.
- **Formal counterexamples & repair**: `not_exists_uniform_integral_bound_at`, `counterexample_lemma_integral_bound_unbounded_near_one`, and `lemma_integral_bound_repaired` in `Papers/arxiv_2508_08562/Appendix.lean`.
