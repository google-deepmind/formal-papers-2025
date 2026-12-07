# Formalization of `arXiv:2511.11530v1` — *Exploring the Zipf Distribution Through the Lens of Mixtures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero,
> *Exploring the Zipf Distribution Through the Lens of Mixtures*,
> [`arXiv:2511.11530v1`](https://arxiv.org/abs/2511.11530v1) (2025-11-14).

- **Root module**: `Papers/arxiv_2511_11530.lean` (`Papers.arxiv_2511_11530`)
- **Supporting mathematical infrastructure**:
  - `PaperLib/InformationTheory/Entropy/Shannon.lean`: discrete Shannon entropy (`InformationTheory.shannonEntropy`)
  - `PaperLib/Analysis/SpecialFunctions/PolylogIntegral.lean`: Bose–Einstein integral representation and slit-plane analytic continuation of `Complex.polylog`
  - `PaperLib/Probability/Concentration/GeometricSum.lean`: shifted geometric distribution on `{1, 2, ...}` (`ProbabilityTheory.shiftedGeometricMeasure`)
  - `PaperLib/Probability/Distributions/MixedZTPoisson/Basic.lean`: zero-truncated Poisson family on `[0, ∞)`, MZTP/ZTMP classes, strict MZTP overdispersion, and Valero et al. (2010) necessity
  - `PaperLib/Probability/Distributions/MixedZTPoisson/StoppedSum.lean`: Valero et al. (2013) stopped-sum subordinator sufficiency

## Source & Attribution

- **Title**: *Exploring the Zipf Distribution Through the Lens of Mixtures*
- **Author(s)**: Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero
- **Source**: [https://arxiv.org/abs/2511.11530](https://arxiv.org/abs/2511.11530)
  (latest staged arXiv record: [`arXiv:2511.11530v1`](https://arxiv.org/abs/2511.11530v1),
  submitted 2025-11-14)
- **Copyright**: Copyright © 2025 Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero
  (retained by the original authors under CC BY 4.0).
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_11530.lean` and
  `Papers/arxiv_2511_11530/*.lean`) and this `README.md` file are a modified, adapted work
  generated autonomously by AI from the source preprint: informal definitions, propositions,
  theorems, and corollaries were translated into Lean 4 declarations with machine-checked proofs,
  with three minor statement discrepancies documented and repaired under
  `## Formalization Notes` below. Nothing in this formalization implies endorsement by, or
  affiliation with, the original authors or copyright holders.

## Formalization Notes

Three localized expression discrepancies in `template.tex`
(`arXiv:2511.11530v1`) are false as printed under all standing hypotheses while leaving all
main theorems (`prop:teo-geozipf`, `prop:teorema2`, and Corollary 1) intact. Each is paired with a
compiling standard-Lean-axioms counterexample and a repaired theorem in `Papers.arxiv_2511_11530`:

1. **Sign of the log-log intercept (`template.tex:155`, Section 2 `\label{section_zipf}`, `arXiv:2511.11530v1`)**:
   - *Printed statement*: Taking logarithms of Eq. `(1)`,
     $P(X = x) = x^{-\alpha}/\zeta(\alpha)$, is described as giving a straight line in log-log
     scale with slope $-\alpha$ and intercept $\log(\zeta(\alpha))$.
   - *Discrepancy & repair*: Because $\zeta(\alpha) = \sum_{i=1}^\infty i^{-\alpha} > 1$ for
     $\alpha > 1$, one has $\log P(X = x) = -\alpha \log x - \log(\zeta(\alpha))$, so the vertical
     intercept at $\log x = 0$ ($x = 1$) is $-\log(\zeta(\alpha)) < 0$ rather than
     $+\log(\zeta(\alpha)) > 0$.
   - *Lean declarations* (`Papers/arxiv_2511_11530/ZipfMoments.lean`):
     `Papers.arxiv_2511_11530.zipf_log_pmf_one_ne_log_riemannZeta` (general refutation for all
     $\alpha > 1$), `Papers.arxiv_2511_11530.zipf_two_log_intercept_counterexample` (concrete
     witness at $\alpha = 2$), and `Papers.arxiv_2511_11530.zipf_log_pmf_eq` (repaired identity).

2. **Missing $1 / \Gamma(\alpha)$ factor in Eq. `(12)` (`template.tex:255`, Section 3 Proof of Theorem 1 `\label{prop:teo-geozipf}`, `arXiv:2511.11530v1`)**:
   - *Printed statement*: The middle equality of Eq. `(12)` prints
     $$\frac{z}{\zeta(\alpha)\Gamma(\alpha)} \int_0^{+\infty} \frac{s^{\alpha - 1}}{e^s - z}\,ds = \frac{1}{\zeta(\alpha)} \int_0^{+\infty} \frac{s^{\alpha - 1}}{\frac{e^s}{z} - 1}\,ds = \frac{Li_\alpha(z)}{Li_\alpha(1)}.$$
   - *Discrepancy & repair*: Moving $z \neq 0$ into the denominator changes $\frac{z}{e^s - z}$ into
     $\frac{1}{e^s/z - 1}$ without absorbing $\Gamma(\alpha)$, dropping the factor $1/\Gamma(\alpha)$
     whenever $\Gamma(\alpha) \neq 1$ (for example at $\alpha = 3, z = 1/2$, where $\Gamma(3) = 2$).
     Theorem 1 itself (`Papers.arxiv_2511_11530.zipfMeasure_eq_bind_shiftedGeometricMeasure`)
     remains completely valid.
   - *Lean declarations* (`Papers/arxiv_2511_11530/GeometricMixture.lean`):
     `Papers.arxiv_2511_11530.zipfEq12PrintedExpr`,
     `Papers.arxiv_2511_11530.erratum_eq12_line255_counterexample` (proving
     `zipfEq12PrintedExpr 3 (1 / 2) = 2 * pgf id (zipfMeasure 3) (1 / 2)`),
     `Papers.arxiv_2511_11530.zipf_eq12_repaired` (restoring `(Real.Gamma α)⁻¹` for $z \neq 0$),
     and `Papers.arxiv_2511_11530.zipf_pgf_eq_boseEinstein_integral_form` (numerator-cleared form
     also valid at $z = 0$).

3. **Left-hand side symbol $n_i$ vs. $i$ in the Section 4 ZTP method-of-moments equation (`template.tex:347`, Section 4 `\label{section_poc}`, `arXiv:2511.11530v1`)**:
   - *Printed statement*: Displayed equation `(line 347)` writes
     $$n_i = \frac{\lambda_i}{1 - \exp(-\lambda_i)}, \quad i = 1 \cdots m,$$
     where $n_i$ is defined on line 350 as the number of words occurring with frequency $i$.
   - *Discrepancy & repair*: As the surrounding prose on lines 345–346, 350, and 358 confirms, the
     ZTP mean $\lambda_i / (1 - e^{-\lambda_i}) \in [1, \infty)$ is equated to the observed word
     frequency $i$, not to the word count $n_i$. Substituting $n_i$ on the Chapter 1 table
     (`\label{tab:freq_chapter1}`, `template.tex:455–468`) fails at $i = 1$ ($n_1 = 555 \neq 1$),
     has no solution on $[0, \infty)$ at $i = 8$ ($n_8 = 0$), and forces $\lambda_9 = 0$ at $i = 9$
     ($n_9 = 1$). Note also that in Eq. `(7)` (`\label{eq:polylogexpression}`, `template.tex:202–204`),
     the reciprocal-exponential integrand $\frac{t^{\alpha - 1}}{e^t / z - 1}$ requires $z \neq 0$
     while the numerator form $\frac{z t^{\alpha - 1}}{e^t - z}$ (`Complex.boseEinsteinIntegral`)
     extends across $z = 0$.
   - *Lean declarations* (`Papers/arxiv_2511_11530/IllustrativeExample.lean` &
     `Papers/arxiv_2511_11530/EmpiricalFrequencyTables.lean`):
     `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_one`,
     `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_eight`,
     `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_nine`,
     `Papers.arxiv_2511_11530.existsUnique_ztpMean_eq_natCast`,
     `Papers.arxiv_2511_11530.mobyDickCh1_ztpMomentEstimate_repaired`, and
     `Papers.arxiv_2511_11530.mobyDickCh135_ztpMomentEstimate_repaired`.

### Scope Note on External Empirical Computations

All formalizable mathematical statements in Sections 1–4 and Appendices A–B of
`template.tex` (including the Section 4 Zipf MLE existence and ZTP
method-of-moments inversion, empirical and theoretical MZTP CDFs, and Appendix B *Moby Dick*
Chapters 1 and 135 frequency-of-frequencies tables and Table 3 integer summaries) are formalized.
Numerical MLE confidence intervals and R `ks.test` statistics/p-values across the 135 chapters in
Table 3, computed externally from raw Project Gutenberg full text, lie
outside self-contained mathematical proofs and are not recomputed from external corpora.

## Module Architecture

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2511_11530.lean` | Umbrella module re-exporting all sections. |
| `Papers/arxiv_2511_11530/ZipfAnalytic.lean` | Section 2 umbrella re-exporting `ZipfMoments`, `ZipfMLE`, `ZipfEntropy`, and `ZipfGeneratingFunction`. |
| `Papers/arxiv_2511_11530/ZipfMoments.lean` | Section 2.1–2.2: Zipf PMF characterization, parameter domain `(1, ∞)`, log-log linearity and low-value/tail concentration, sharp `k`-th moment existence, mean, and variance. |
| `Papers/arxiv_2511_11530/ZipfMLE.lean` | Section 2.3: Zipf MLE log-moment equation, sample log-likelihood derivative, strict concavity, and unique MLE existence and strict global optimality. |
| `Papers/arxiv_2511_11530/ZipfEntropy.lean` | Section 2.4: closed form for `InformationTheory.shannonEntropy (zipfMeasure α)` and Visser (2013) maximum Shannon entropy characterization. |
| `Papers/arxiv_2511_11530/ZipfGeneratingFunction.lean` | Section 2.5: Zipf PGF via polylogarithms, Bose–Einstein integral representation, slit-plane analytic continuation, and concrete moment/PGF benchmarks. |
| `Papers/arxiv_2511_11530/ShiftedGeometricMZTP.lean` | Section 3 & Appendix A.2: PGF and exponential reparametrization `s = -log(1 - p)` for `ProbabilityTheory.shiftedGeometricMeasure`, Valero et al. (2022) Theorem 3 geometric-as-MZTP representation, and `geometric_half_isMixedZTPoisson_witness`. |
| `Papers/arxiv_2511_11530/GeometricMixture.lean` | Section 3 & Appendix A.1: Theorem 1 (Zipf as geometric mixture via PGF and PMF in both `s` and `p` parametrizations) and Eq. `(12)` counterexample/repair. |
| `Papers/arxiv_2511_11530/ZTPMixture.lean` | Section 3 & Appendix A.2: MZTP mixing density `f(λ; α)`, Theorem 2(a) (via PGF and Appendix A.2 PMF Fubini exchanges), strict MZTP variance overdispersion with matched mean, and Theorem 2(b) (Zipf is not ZTMP). |
| `Papers/arxiv_2511_11530/ZipfPoissonStoppedSum.lean` | Section 3 (Corollary 1): `Zipf-PSS(α, r)` moments, zero-truncation invariance, and Corollary 1 showing `Zipf-PSS` is a Mixed Poisson distribution. |
| `Papers/arxiv_2511_11530/EmpiricalFrequencyTables.lean` | Section 4: ZTP method-of-moments inversion, empirical frequency and rate distributions, empirical and theoretical MZTP CDFs, mean matching, and table Zipf MLE existence/uniqueness. |
| `Papers/arxiv_2511_11530/IllustrativeExample.lean` | Section 4 & Appendix B: *Moby Dick* Chapters 1 and 135 verified tables and summaries, empirical MZTP mean matching, unique table Zipf MLE, and line 347 LHS `n_i` counterexamples/repair. |

## Source-to-Lean Correspondence

| Source item (`template.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Section 2, Eq. `(1)` `\label{eqn_zipf_pmf}` & parameter space `(1, ∞)` (lines 145–150) | `ZipfMoments.lean` | `Papers.arxiv_2511_11530.eq_zipfMeasure_iff`, `Papers.arxiv_2511_11530.map_eq_zipfMeasure_iff`, `Papers.arxiv_2511_11530.zipf_pmf_eq`, `Papers.arxiv_2511_11530.zipf_pmf_pos`, `Papers.arxiv_2511_11530.zipf_pmf_pos_iff`, `Papers.arxiv_2511_11530.zipf_pmf_zero`, `Papers.arxiv_2511_11530.isProbabilityMeasure_zipf`, `Papers.arxiv_2511_11530.isProbabilityMeasure_zipf_iff`, `Papers.arxiv_2511_11530.summable_zipf_kernel_iff`, `Papers.arxiv_2511_11530.hasSum_zipf_kernel` |
| Section 2, log-log form & low-value/tail concentration (line 155; see Formalization Note 1) | `ZipfMoments.lean` | `Papers.arxiv_2511_11530.zipf_log_pmf_eq`, `Papers.arxiv_2511_11530.zipf_log_pmf_one_ne_log_riemannZeta`, `Papers.arxiv_2511_11530.zipf_two_log_intercept_counterexample`, `Papers.arxiv_2511_11530.riemannZeta_re_strictAntiOn`, `Papers.arxiv_2511_11530.zipf_pmf_one_strictMonoOn`, `Papers.arxiv_2511_11530.zipf_Iic_strictMonoOn`, `Papers.arxiv_2511_11530.zipf_Ioi_strictAntiOn` |
| Section 2, Eq. `(2)` `\label{eq:zipfmoment}` (`k`-th moment iff `α > k + 1`, lines 166–169) | `ZipfMoments.lean` | `Papers.arxiv_2511_11530.zipf_moment_integrable_iff`, `Papers.arxiv_2511_11530.zipf_moment_natCast_integrable_iff`, `Papers.arxiv_2511_11530.zipf_moment_eq`, `Papers.arxiv_2511_11530.zipf_moment_natCast_eq`, `Papers.arxiv_2511_11530.zipf_moment_hasSum` |
| Section 2, Eq. `(3)` `\label{eq:zipfE}` (mean iff `α > 2`, lines 171–173) | `ZipfMoments.lean` | `Papers.arxiv_2511_11530.zipf_mean_integrable_iff`, `Papers.arxiv_2511_11530.zipf_mean_natCast_integrable_iff`, `Papers.arxiv_2511_11530.zipf_mean_eq`, `Papers.arxiv_2511_11530.zipf_mean_natCast_eq` |
| Section 2, Eq. `(4)` `\label{eq:zipfVar}` (variance iff `α > 3`, lines 176–178) | `ZipfMoments.lean` | `Papers.arxiv_2511_11530.zipf_var_finite_iff`, `Papers.arxiv_2511_11530.zipf_var_natCast_finite_iff`, `Papers.arxiv_2511_11530.zipf_var_eq_second_moment_sub_mean_sq`, `Papers.arxiv_2511_11530.zipf_var_eq`, `Papers.arxiv_2511_11530.zipf_var_natCast_eq` |
| Section 2, MLE log-moment equation & unique root (lines 180–185) | `ZipfMLE.lean` | `Papers.arxiv_2511_11530.integrable_log_zipfMeasure`, `Papers.arxiv_2511_11530.integral_log_zipfMeasure_pos`, `Papers.arxiv_2511_11530.integral_log_zipfMeasure_eq`, `Papers.arxiv_2511_11530.integral_log_zipfMeasure_strictAntiOn`, `Papers.arxiv_2511_11530.existsUnique_integral_log_zipfMeasure_eq`, `Papers.arxiv_2511_11530.zipfAvgLogLikelihood`, `Papers.arxiv_2511_11530.zipfAvgLogLikelihood_eq_mean_log_pmf`, `Papers.arxiv_2511_11530.hasDerivAt_zipfAvgLogLikelihood`, `Papers.arxiv_2511_11530.deriv_zipfAvgLogLikelihood_eq_zero_iff`, `Papers.arxiv_2511_11530.strictConcaveOn_zipfAvgLogLikelihood`, `Papers.arxiv_2511_11530.existsUnique_deriv_zipfAvgLogLikelihood_eq_zero`, `Papers.arxiv_2511_11530.existsUnique_zipf_mle` |
| Section 2, maximum Shannon entropy (Visser 2013, line 187) | `Shannon.lean` & `ZipfEntropy.lean` | `InformationTheory.shannonEntropy`, `Papers.arxiv_2511_11530.shannonEntropy_zipfMeasure`, `Papers.arxiv_2511_11530.shannonEntropy_zipfMeasure_ne_top`, `Papers.arxiv_2511_11530.zipfMeasure_max_entropy`, `Papers.arxiv_2511_11530.zipfMeasure_max_entropy_eq_iff`, `Papers.arxiv_2511_11530.existsUnique_zipfMeasure_max_entropy_of_log_mean` |
| Section 2, Eqs. `(5)`–`(7)` `\label{eq:pgfzipf}`, `\label{eq:polylogexpression}` (lines 190–204) | `ZipfGeneratingFunction.lean` & `PolylogIntegral.lean` | `Complex.boseEinsteinIntegral`, `Complex.analyticOnNhd_boseEinsteinIntegral`, `Complex.polylog_eq_boseEinsteinIntegral`, `Papers.arxiv_2511_11530.zipf_pgf_eq_polylog_div`, `Papers.arxiv_2511_11530.zipf_pgf_eq_boseEinsteinIntegral_div`, `Papers.arxiv_2511_11530.boseEinsteinIntegral_eq_div_exp_div_paper`, `Papers.arxiv_2511_11530.zipf_pgf_boseEinstein_analytic_continuation` |
| Section 3, Eq. `(8)` `\label{eq:pgfPositivePoisson}` & ZTP on `[0, ∞)` (lines 218–224) | `MixedZTPoisson/Basic.lean` | `ProbabilityTheory.ztPoissonMeasure`, `ProbabilityTheory.ztpPgfFun`, `ProbabilityTheory.pgf_ztPoissonMeasure`, `ProbabilityTheory.continuous_ztpPgfFun_fst`, `ProbabilityTheory.ztpMean`, `ProbabilityTheory.ztpVar` |
| Section 3, strict MZTP variance > ZTP variance remark (line 216) | `MixedZTPoisson/Basic.lean` & `ZTPMixture.lean` | `ProbabilityTheory.strictConvexOn_ztpSecondMomentOfMean`, `ProbabilityTheory.variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure`, `Papers.arxiv_2511_11530.integral_natCast_ztPoissonMeasure_ztpMeanInv_zipfMeasure`, `Papers.arxiv_2511_11530.variance_ztPoissonMeasure_lt_variance_zipfMeasure` |
| Section 3, Valero et al. (2022) Theorem 3 (`\label{eq:mixinggeo}`, lines 225–233, 301–304, 429) | `GeometricSum.lean` & `ShiftedGeometricMZTP.lean` | `ProbabilityTheory.shiftedGeometricMeasure`, `Papers.arxiv_2511_11530.geomZtpMixDensity`, `Papers.arxiv_2511_11530.geomZtpMixMeasure`, `Papers.arxiv_2511_11530.geometric_pgf_eq_integral_ztp`, `Papers.arxiv_2511_11530.shiftedGeometricMeasure_eq_mixedZTPoissonMeasure`, `Papers.arxiv_2511_11530.geomZtpMixDensityExp`, `Papers.arxiv_2511_11530.expGeom_pgf_eq_integral_ztp`, `Papers.arxiv_2511_11530.expGeom_pmf_eq_integral_ztp`, `Papers.arxiv_2511_11530.geometric_half_isMixedZTPoisson_witness` |
| Section 3, Theorem 1 (`\label{prop:teo-geozipf}`, lines 237–262) & Appendix A.1 (`\label{eq:altproofT1}`, lines 399–416; see Formalization Note 2) | `GeometricMixture.lean` | `Papers.arxiv_2511_11530.expGeomParam_neg_log_one_sub`, `Papers.arxiv_2511_11530.neg_log_one_sub_expGeomParam`, `Papers.arxiv_2511_11530.zipfGeomMixDensity`, `Papers.arxiv_2511_11530.zipfGeomMixMeasure`, `Papers.arxiv_2511_11530.zipf_pmf_eq_integral_geom_pmf`, `Papers.arxiv_2511_11530.zipf_pgf_eq_integral_geom_pgf`, `Papers.arxiv_2511_11530.zipfMeasure_eq_bind_shiftedGeometricMeasure`, `Papers.arxiv_2511_11530.zipfGeomMixDensityP`, `Papers.arxiv_2511_11530.zipfMeasure_eq_bind_shiftedGeometricMeasure_p`, `Papers.arxiv_2511_11530.erratum_eq12_line255_counterexample`, `Papers.arxiv_2511_11530.zipf_eq12_repaired` |
| Section 3, Valero et al. (2010) Theorems 1–2 (`ZTMP ⊆ MZTP` & analytic PGF left-limit necessity, lines 271–278) | `MixedZTPoisson/Basic.lean` | `ProbabilityTheory.ztMixedPoissonMeasure`, `ProbabilityTheory.exists_mixedZTPoissonMeasure_eq_ztMixedPoissonMeasure`, `ProbabilityTheory.IsZTMixedPoisson.isMixedZTPoisson`, `ProbabilityTheory.ztmpPgfComplex`, `ProbabilityTheory.tendsto_ztmpPgfComplex_atBot`, `ProbabilityTheory.not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot` |
| Section 3, Theorem 2(a) (`\label{prop:teorema2}`, lines 280–309, 316) & Appendix A.2 (`\label{eq:altproofT2}`, lines 417–437) | `ZTPMixture.lean` | `Papers.arxiv_2511_11530.zipfZTPMixDensity`, `Papers.arxiv_2511_11530.zipfZTPMixMeasure`, `Papers.arxiv_2511_11530.zipfZTPMixMeasure_map_singleton`, `Papers.arxiv_2511_11530.zipfZTPMixMeasure_Ioo_pos`, `Papers.arxiv_2511_11530.zipf_pgf_eq_integral_ztp`, `Papers.arxiv_2511_11530.zipf_pmf_eq_integral_ztp`, `Papers.arxiv_2511_11530.zipfMeasure_eq_mixedZTPoissonMeasure`, `Papers.arxiv_2511_11530.isMixedZTPoisson_zipfMeasure` |
| Section 3, Theorem 2(b) (`\label{prop:teorema2}`, lines 287, 310–319) | `ZTPMixture.lean` | `Papers.arxiv_2511_11530.not_isZTMixedPoisson_zipfMeasure`, `Papers.arxiv_2511_11530.zipf_two_mztp_not_ztmp_witness` |
| Section 3, Valero et al. (2013) Theorem 3 & Corollary 1 (lines 327–336) | `MixedZTPoisson/StoppedSum.lean` & `ZipfPoissonStoppedSum.lean` | `ProbabilityTheory.compoundPoissonMeasure_eq_mixedPoissonMeasure_of_cond_compl_zero`, `Papers.arxiv_2511_11530.zipfPSSMeasure`, `Papers.arxiv_2511_11530.cond_compl_zero_zipfMeasure`, `Papers.arxiv_2511_11530.zipfPSSMixingMeasure`, `Papers.arxiv_2511_11530.zipfPSSMeasure_eq_mixedPoissonMeasure`, `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure_of_one_lt`, `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure`, `Papers.arxiv_2511_11530.isMixedPoisson_zipfPSSMeasure_of_real_pos` |
| Section 4 (`\label{section_poc}`, lines 338–380) & Appendix B (`\label{app_poc}`, Table 3 rows 1 & 135, lines 441–535, 668; see Formalization Note 3) | `EmpiricalFrequencyTables.lean` & `IllustrativeExample.lean` | `Papers.arxiv_2511_11530.ztpMomentEstimate`, `Papers.arxiv_2511_11530.existsUnique_ztpMean_eq_natCast`, `Papers.arxiv_2511_11530.empiricalFreqMeasure`, `Papers.arxiv_2511_11530.empiricalZtpLambdaMeasure`, `Papers.arxiv_2511_11530.cdf_map_empiricalZtpLambdaMeasure_eq`, `Papers.arxiv_2511_11530.continuous_cdf_map_zipfZTPMixMeasure`, `Papers.arxiv_2511_11530.strictMonoOn_cdf_map_zipfZTPMixMeasure`, `Papers.arxiv_2511_11530.tableAvgLogLikelihood_eq_integral_log_pmf`, `Papers.arxiv_2511_11530.existsUnique_table_zipf_mle`, `Papers.arxiv_2511_11530.mobyDickCh1Table`, `Papers.arxiv_2511_11530.mobyDickCh135Table`, `Papers.arxiv_2511_11530.mobyDickCh1_distinctFreqs`, `Papers.arxiv_2511_11530.mobyDickCh135_distinctFreqs`, `Papers.arxiv_2511_11530.mobyDickCh1_min_max_freq`, `Papers.arxiv_2511_11530.mobyDickCh135_min_max_freq`, `Papers.arxiv_2511_11530.mobyDickCh1_zipf_mle_existsUnique`, `Papers.arxiv_2511_11530.mobyDickCh135_zipf_mle_existsUnique`, `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_one`, `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_eight`, `Papers.arxiv_2511_11530.erratum_sec4_line347_ch1_at_nine`, `Papers.arxiv_2511_11530.mobyDickCh1_ztpMomentEstimate_repaired`, `Papers.arxiv_2511_11530.mobyDickCh135_ztpMomentEstimate_repaired` |
