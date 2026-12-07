# `arxiv-2508.16813` — On the Supremum of Random Cusp Forms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Bingrong Huang, Stephen Lester, Igor Wigman, and Nadav Yesha, *"On the supremum of random cusp
> forms"*, `arXiv:2508.16813v1` (`random_mod_forms_sup24b.tex`).

## Source & Attribution

- **Title**: *On the supremum of random cusp forms*
- **Author(s)**: Bingrong Huang, Stephen Lester, Igor Wigman, Nadav Yesha
- **Copyright**: Copyright © 2025 Bingrong Huang, Stephen Lester, Igor Wigman, Nadav Yesha
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16813 (`arXiv:2508.16813v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an even weight $k \ge 12$ ($k \ne 14$, so $N_k = \dim_{\mathbb{C}} S_k(\mathrm{SL}_2(\mathbb{Z}))
\ge 1$) and a Petersson-orthonormal basis $\{f_j\}_{j=1}^{N_k}$ of $S_k(\mathrm{SL}_2(\mathbb{Z}))$,
consider the spherical random cusp form
$$g_k(z) = \sum_{j=1}^{N_k} a_j f_j(z), \qquad h_k(z) = y^{k/2} g_k(z),$$
where $(a_j)_{j=1}^{N_k}$ is drawn uniformly on the complex unit sphere
$S_{\mathbb{C}}^{2 N_k - 1} \subset \mathbb{C}^{N_k}$. Its covariance kernel
$r_k(z, w) = \mathbb{E}[h_k(z) \overline{h_k(w)}]$ is basis-independent and coincides up to the
scalar factor $\frac{k-1}{8\pi N_k}$ with the normalized weight-$k$ Bergman kernel $R_k(z, w)$.

The formalization establishes all main results of the preprint unconditionally under standard Lean
axioms:
- **Compact supremum (`thm_mean_mag_exp_conc`, `cor_exp_decay_prob`)**: for every fixed compact
  subdomain $\mathcal{K} \subseteq \mathcal{D}$ of positive hyperbolic area, the supremum
  $\mathcal{M}_k = \sup_{z \in \mathcal{K}} |h_k(z)|$ satisfies
  $\mathbb{E}[\mathcal{M}_k] \asymp_{\mathcal{K}} \sqrt{\log k}$,
  $|\mu_k - \mathbb{E}[\mathcal{M}_k]| \le C_{\mathcal{K}}$, and
  $\mathbb{P}(|\mathcal{M}_k - \mu_k| > r) \le 2 e^{-c r^2}$.
- **Global supremum (`thm_sup_bnd_glob`, `cor_exp_decay_prob_glob`)**: over the full modular
  fundamental domain $\mathcal{D}$ (equivalently over all of $\mathbb{H}$),
  $\mathcal{M}_k^g = \sup_{z \in \mathcal{D}} |h_k(z)|$ satisfies
  $k^{1/4} \ll \mathbb{E}[\mathcal{M}_k^g] \ll k^{1/4} \sqrt{\log k}$,
  $|\mu_k^g - \mathbb{E}[\mathcal{M}_k^g]| \le C k^{1/4}$, and
  $\mathbb{P}(|\mathcal{M}_k^g - \mu_k^g| > r) \le 2 e^{-c r^2 / k^{1/2}}$.
- **Almost sure bounds (`almost_sure_compact_sup_le`, `almost_sure_global_sup_le`,
  `almost_sure_univ_sup_le`)**: on the infinite product probability space `admissibleWeightProb`
  (`Measure.infinitePi`) of independent random cusp forms over all admissible even weights,
  Borel–Cantelli yields $\sup_{z \in \mathcal{K}} |h_k(z)| \le C \sqrt{\log k}$ and
  $\sup_{z \in \mathbb{H}} |h_k(z)| \le C k^{1/4} \sqrt{\log k}$ almost surely.
- **Deterministic optimality (`exists_cuspForm_supNormOn_compact_ge`,
  `exists_cuspForm_supNormOn_univ_ge`)**: Sarnak's deterministic lower bounds
  $\gg_{\mathcal{K}} \sqrt{k} \|f\|_2$ on $\mathcal{K}$ and $\gg k^{3/4} \|f\|_2$ on
  $\mathbb{H}$.

## Scope and Formalization Boundaries

- All definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries of
  `arXiv:2508.16813v1` (`random_mod_forms_sup24b.tex`) are
  formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero external axioms or open-conjecture hypotheses.
- Three intermediate statement discrepancies in `arXiv:2508.16813v1` (documented in
  [Formalization Notes](#formalization-notes)) are refuted by compiling Lean counterexamples and formalized in both
  their sharp repaired forms and asymptotic equivalences so that all downstream main theorems hold as
  stated.
- Heuristic background discussions in Section 2 (such as the predicted $O_\mathcal{K}(k^\varepsilon)$
  compact ansatz for Hecke cusp forms, Section 2.2.3 non-Gaussian/Kähler heuristics, and the Section
  2.2.5 heuristic upper bound on the $1 \times \sqrt{k}$ maximal-variance rectangle) are prose
  conjectures/remarks rather than numbered mathematical claims.

## Module Structure

- [`Papers/arxiv_2508_16813.lean`](Papers/arxiv_2508_16813/): Umbrella re-exporting all ten
  submodules.
- [`Setup.lean`](Papers/arxiv_2508_16813/Setup.lean): Cusp-form dimension `dimCuspForm` and bounds, Petersson inner
  product/norm/ONB infrastructure (`peterssonNorm`, `IsPeterssonONB`, `peterssonBasis`), elliptic
  neighborhoods (`ellipticPoint`, `ellipticNbhd`, `bulkDomain`, `fdTrunc`), spherical random cusp
  form `randomCuspForm`, normalized field `normalizedRandomCuspForm`, `supNormOn`, `lpNormOn`,
  covariance kernel `covarKernel`, ONB-invariance of covariance and induced laws, and Gaussian–chi
  coupling (`gaussianMeasure`, `zetaNorm`, `gaussianNormalizedCuspForm`).
- [`IncompleteGammaSum.lean`](Papers/arxiv_2508_16813/IncompleteGammaSum.lean): Truncated Gamma series tail estimate
  (`incompleteGammaSum_le`), complex Laplace transform
  (`integral_Ioi_pow_mul_exp_neg_complex`), Poisson summation identity
  (`poisson_gamma_tsum_identity`), shifted discrete Gaussian sums
  (`tsum_exp_neg_sq_le`), and lattice-interval counting lower bounds
  (`card_int_sub_le_ge_lower`).
- [`BergmanBulk.lean`](Papers/arxiv_2508_16813/BergmanBulk.lean): Reproducing-kernel covariance relation
  (`covarKernel_eq_normBergmanKernel`),
  off-diagonal bulk Bergman kernel asymptotic (`thm_bergman`), bulk
  variance asymptotics (`prop_bulk_variance_sum`, `prop_bulk_variance`),
  and positive-area excision (`exists_pos_volume_inter_bulkDomain`).
- [`BergmanCusp.lean`](Papers/arxiv_2508_16813/BergmanCusp.lean): Parabolic Fourier approximation near the cusp
  (`normBergmanKernel_diag_parabolic_approx`), near-cusp Bergman bounds
  (`thm_nearthecusp_i`, `thm_nearthecusp_ii`, `thm_nearthecusp_iii_low`, `thm_nearthecusp_iii_high`), Steiner's global $O(k^{3/4})$ bound
  (`supNormOn_univ_normalizedCuspForm_le_mul_rpow`), uniform
  diagonal covariance estimates (`prop_nearthecusp_i`–`prop_nearthecusp_iii_high`), and high-variance points (`exists_fd_covarKernel_ge_mul_sqrt`).
- [`LpConcentration.lean`](Papers/arxiv_2508_16813/LpConcentration.lean): Diagonal covariance `covarDiag`,
  $L^p$–$L^\infty$–$L^2$ interpolation (`lpNormOn_sub_normalizedCuspForm_le`),
  spherical Lévy concentration (`lpNormOn_concentration_around_median`),
  expectation–median gap (`abs_expectation_lpNormOn_sub_median_le`),
  exact $p$-th moment identity (`rpow_expectation_lpNormOn_rpow_eq`),
  $L^p$-moment-to-median bound (`abs_lpNormOn_moment_sub_median_le`), and
  expected $L^p$ / supremum concentration theorems (`thm_expectation_lpNorm_compact`,
  `thm_compact_sup_concentration`, `thm_global_sup_concentration_of_sup_bound`).
- [`Perturbation.lean`](Papers/arxiv_2508_16813/Perturbation.lean): Cauchy circle-integral derivative bound and cusp-form
  Lipschitz perturbation estimate (`prop_cusp_form_perturbation_bound`), truncated-domain hyperbolic cap area lower bound
  (`volume_fdTrunc_inter_closedBall_ge`), supremum-to-$L^p$ reduction
  (`expectation_supNormOn_fdTrunc_le`), and uniform sphere positivity
  (`exists_pos_lower_bound_supNormOn_sphere`).
- [`Errata.lean`](Papers/arxiv_2508_16813/Errata.lean): Compiling counterexamples (`not_lem_transform_unrepaired`,
  `sphereProb_two_cos_pi_div_three_lt_norm_ne_unrepaired`, `not_lem_lpAsymp_unrepaired`), Gamma
  factor definitions (`exactGammaFactor`, `sourceGammaFactor`), Stirling bounds
  (`exactGammaFactor_le_mul_sqrt`, `mul_sqrt_le_exactGammaFactor`), and the uniform $O(1 / \sqrt{N})$
  equivalence (`abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit`).
- [`CompactSupremum.lean`](Papers/arxiv_2508_16813/CompactSupremum.lean): Compact expected $L^p$ asymptotic
  (`thm_expectation_lpNorm_compact_sourceGamma`, `\label{thm:expectationlpnorm}` (i)), upper and
  lower expected compact supremum bounds (`thm_compact_sup_expectation_upper`,
  `thm_compact_sup_expectation_lower`), Theorem 1 (`thm_mean_mag_exp_conc`), Corollary 1 (`cor_exp_decay_prob`),
  and Sarnak's compact optimality lower bound (`exists_cuspForm_supNormOn_compact_ge`).
- [`GlobalSupremum.lean`](Papers/arxiv_2508_16813/GlobalSupremum.lean): Global $L^p$ asymptotics
  (`thm_expectation_lpNorm_global`, `thm_expectation_lpNorm_global_sourceGamma`,
  `\label{thm:expectationlpnorm}` (ii)), Gaussian–spherical coupling and global lower/upper
  expected supremum bounds (`thm_global_sup_expectation_lower`, `thm_global_sup_expectation_upper`),
  Theorem 2 (`thm_sup_bnd_glob`), Corollary 2 (`cor_exp_decay_prob_glob`), Sarnak's global optimality bound
  (`exists_cuspForm_supNormOn_univ_ge`), elliptic-point vanishing (`covarKernel_I_eq_zero_of_mod_four`),
  and the $k = 26$ threshold witness (`not_prop_nearthecusp_iii_high_without_threshold`).
- [`AlmostSureBounds.lean`](Papers/arxiv_2508_16813/AlmostSureBounds.lean): Canonical independent product probability
  measure (`admissibleWeightProb` via `Measure.infinitePi`), almost-sure compact and global
  supremum bounds (`almost_sure_compact_sup_le`, `almost_sure_global_sup_le`,
  `almost_sure_univ_sup_le`), and joint intended-domain non-vacuity witness
  (`witness_joint_compact_global_almost_sure` at `K = fdTrunc 2`, `k = 12, 24`).

## Reusable Upstream Libraries

Built directly on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- `TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula` (`CuspForm.dimension_level_one`) and
  `TauCeti.NumberTheory.ModularForms.Petersson.Basic` (`CuspForm.peterssonInnerFd`).
- `TauCeti.Probability.Distributions.Uniform.Sphere.{Basic,Measure,Concentration,Norm}`,
  `TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Affine,Modulus}`, and
  `TauCeti.Probability.Distributions.Chi.Moments`.
- `PaperLib.NumberTheory.Modular.TruncatedDomain` (`ModularGroup.truncatedFundamentalDomain`),
  `PaperLib.Analysis.SpecialFunctions.StirlingGamma`,
  `PaperLib.Probability.Independence.BorelCantelli`,
  `PaperLib.Probability.Concentration.SphericalLevy`,
  `PaperLib.NumberTheory.HyperbolicLattice.ModularGroupCounting`,
  `PaperLib.NumberTheory.ModularForms.BergmanKernel`, and
  `PaperLib.NumberTheory.ModularForms.BergmanReproducing`.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for three verified statement discrepancies in `arXiv:2508.16813v1`
(`lem:transform`, `lem:LpAsymp`/`thm:expectationlpnorm`, and the threshold in `prop:nearthecusp`
(iii)), together with compiling Lean counterexamples, sharp repairs, and asymptotic equivalence
proofs.

Source: `random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`,
*"On the supremum of random cusp forms"*, Bingrong Huang, Stephen Lester, Igor Wigman, and Nadav
Yesha).

### 1. Non-Parabolic Remainder Exponent Base in `\label{lem:transform}`

1. **Exact source location**: `random_mod_forms_sup24b.tex`,
   Section 4.3 (`\label{lem:transform}` and `\label{eq:cleanR}`–`\label{eq:cleanRerror}`),
   lines 978–1025:
   - Line 983 states for even $k \ge 4$ and $z = x + i y \in \mathbb{H}$ with $y \ge 2$:
     $$R_k(z, z) = \frac{2(4\pi y)^k}{\Gamma(k)} \sum_{m \ge 1} m^{k-1} e^{-4\pi m y} + O\big((1 + y / 3)^{-k + 5}\big).$$
   - Lines 1007–1012 bound the non-parabolic remainder $O\big((1 + 9 y^2 / 64)^{-k/2 + 2} \cdot y\big)$
     by $O\big((1 + y / 3)^{-k + 5}\big)$ for $y \ge 2$.

2. **Mathematical discrepancy**: For $y \ge 2$, the quadratic polynomial $1 + \frac{9}{64} y^2$ does
   not dominate $(1 + \frac{y}{3})^2 = 1 + \frac{2}{3} y + \frac{1}{9} y^2$. In particular, at
   $z = 2i \in \mathcal{D}$ ($y = 2$),
   $$1 + \frac{9}{64} \cdot 2^2 = \frac{25}{16} < \frac{25}{9} = \left(1 + \frac{2}{3}\right)^2.$$
   Writing the non-parabolic sum as the $\pm S$ contribution plus the remaining matrices gives a
   leading non-parabolic term $2 (4 / 5)^k$ along weights $k = 4 m$ (since
   $\ell_{\pm S}(2i, 2i)^4 = (4 / 5)^4$), whereas the remaining non-parabolic terms satisfy
   $(1 + u(2i, \gamma \cdot 2i)) \ge 7 / 4$, contributing $O\big((4 / 7)^{2 m - 2}\big) = o((4 / 5)^{4 m})$.
   Thus the difference between $R_{4m}(2i, 2i)$ and its parabolic Fourier main term has magnitude
   $\ge (4 / 5)^{4 m}$ for all sufficiently large $m$, which grows strictly faster than any constant
   multiple of $(3 / 5)^{4 m - 5} = (1 + 2 / 3)^{-4 m + 5}$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2508_16813/Errata.lean`):
   - `Papers.arxiv_2508_16813.twoI_mem_fd`: verifies $2i \in \mathcal{D}$ (`ModularGroup.fd`).
   - `Papers.arxiv_2508_16813.not_lem_transform_unrepaired_at_twoI`: refutes the existence of any
     constant $C > 0$ such that the parabolic difference at $z = 2i$ is bounded by
     $C (1 + 2 / 3)^{-k + 5}$ across all even $k \ge 4$.
   - `Papers.arxiv_2508_16813.not_lem_transform_unrepaired`: refutes the universal statement over
     $y \ge 2$.

4. **Sharp repair and downstream preservation** (`Papers/arxiv_2508_16813/BergmanCusp.lean`):
   - `Papers.arxiv_2508_16813.normBergmanKernel_diag_parabolic_approx` proves the sharp estimate
     with remainder $O\big((1 + y / 8)^{-k + 5}\big)$ for all even $k \ge 4$ and $y \ge 2$, using the
     exact quadratic inequality $(1 + y / 8)^2 = 1 + y / 4 + y^2 / 64 \le 1 + 9 y^2 / 64$ valid for
     all $y \ge 2$.
   - Because $(1 + 2 / 8)^{-1} = 4 / 5 < e^{-1 / 37}$, all near-cusp decay bounds in
     `\label{thm:nearthecusp}` (`thm_nearthecusp_i`, `thm_nearthecusp_ii`, `thm_nearthecusp_iii_low`,
     `thm_nearthecusp_iii_high`) hold verbatim with remainder $O(e^{-k / 37})$.

### 2. Complex Unit-Sphere Cap Tail and Gamma Factor in `\label{lem:LpAsymp}` and `\label{thm:expectationlpnorm}`

1. **Exact source location**: `random_mod_forms_sup24b.tex`:
   - Section 5.1 (`\label{thm:expectationlpnorm}`, lines 1213–1228): writes the leading $L^p$-moment
     factor
     $$\sqrt{N}\left(\frac{\Gamma\big(\frac{p}{2} + 1\big)\Gamma\big(\frac{2 N - 1}{2}\big)}{\Gamma\big(\frac{p + 2 N - 1}{2}\big)}\right)^{1/p}.$$
   - Section 5.4 (`\label{lem:LpAsymp}`, lines 1417–1467): on lines 1430 and 1451, states for
     $(a_1, \dots, a_N) \in S_{\mathbb{C}}^{2 N - 1}$ and $0 \le \theta \le \pi / 2$ that
     $$\mathbb{P}(|a_1| > \cos\theta) = (\sin\theta)^{2 N - 3},$$
     leading to $\int_0^{\pi / 2} (\cos\theta)^{p - 1} (\sin\theta)^{2 N - 2} \, d\theta = \frac{1}{2} B\big(\frac{p}{2}, \frac{2 N - 1}{2}\big)$.

2. **Mathematical discrepancy**: Writing $a_1 \in \mathbb{C} \cong \mathbb{R}^2$ shows that the
   constraint $|a_1| = 0$ has real codimension $2$ inside $S_{\mathbb{C}}^{2 N - 1} \subset \mathbb{C}^N$
   (real dimension $2 N - 1$): equivalently, $|a_1|^2 \sim \mathrm{Beta}(1, N - 1)$, so for every
   $N \ge 1$ and $0 \le \theta \le \pi / 2$,
   $$\mathbb{P}(|a_1| > \cos\theta) = (\sin\theta)^{2 N - 2}$$
   (exponent $2 N - 2$ rather than $2 N - 3$). Substituting $(\sin\theta)^{2 N - 2}$ into the
   layer-cake integral gives $\int_0^{\pi/2} (\cos\theta)^{p-1} (\sin\theta)^{2N-1}\,d\theta =
   \frac{1}{2} B(p/2, N)$, yielding the exact Gamma factor
   $$\sqrt{N}\left(\frac{\Gamma\big(\frac{p}{2} + 1\big)\Gamma(N)}{\Gamma\big(\frac{p}{2} + N\big)}\right)^{1/p}.$$
   At $p = 2$ on `ModularGroup.fd`, Parseval's identity gives $\mathbb{E}[\|h_k\|_{2, \mathcal{D}}^2] = 1$
   and $\|\sqrt{r_{k,\mathrm{diag}}}\|_{2, \mathcal{D}}^2 = 1$, which agrees with
   $\sqrt{N}\big(\Gamma(2)\Gamma(N)/\Gamma(N+1)\big)^{1/2} = 1$, whereas the half-integer factor
   evaluates to $\sqrt{2 N / (2 N - 1)} \neq 1$. Note that the secondary reference cited on
   line 1427 (`BurqLebeau`, Appendix A) treats real spheres $S_{\mathbb{R}}^{d}$ where a single real
   coordinate has codimension $1$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2508_16813/Errata.lean`):
   - `Papers.arxiv_2508_16813.sphereProb_two_cos_pi_div_three_lt_norm_eq` and
     `Papers.arxiv_2508_16813.sphereProb_two_cos_pi_div_three_lt_norm_ne_unrepaired`: at $N = 2$
     and $\theta = \pi / 3$, prove $\mathbb{P}(|a_1| > \cos(\pi/3)) = 3 / 4 \ne \sqrt{3} / 2 =
     (\sin(\pi/3))^{2 \cdot 2 - 3}$.
   - `Papers.arxiv_2508_16813.not_sphereProb_cos_lt_norm_eq_sin_pow_two_mul_sub_three`: refutes
     the $(\sin\theta)^{2 N - 3}$ tail identity for $N \ge 2$.
   - `Papers.arxiv_2508_16813.not_lem_lpAsymp_unrepaired_at_24` and
     `Papers.arxiv_2508_16813.not_lem_lpAsymp_unrepaired`: refute the half-integer Gamma
     equality in `\label{lem:LpAsymp}` at $k = 24$ ($N_{24} = 2$), $p = 2$, $D' = \mathcal{D}$ by
     Parseval's identity (`1 ≠ √(4 / 3)`).

4. **Sharp repair and equivalence for `\label{thm:expectationlpnorm}`**:
   - `PaperLib/Probability/Concentration/SphericalLevy.lean`
     (`ProbabilityTheory.uniformSphereMeasure_cos_lt_norm_complexSphereSample`,
     `ProbabilityTheory.integral_norm_sum_mul_rpow_complexSphereSample`) and
     `Papers/arxiv_2508_16813/LpConcentration.lean` (`rpow_expectation_lpNormOn_rpow_eq`,
     `thm_expectation_lpNorm_compact`, `thm_expectation_lpNorm_global_of_sup_bound`) prove the
     exact formula with `exactGammaFactor`.
   - `Papers/arxiv_2508_16813/Errata.lean` (`abs_sourceGammaFactor_sub_exactGammaFactor_le_explicit`,
     `abs_sourceGammaFactor_sub_exactGammaFactor_dimCuspForm_le`) proves
     $|\mathrm{sourceGammaFactor}(N, p) - \mathrm{exactGammaFactor}(N, p)| \le 3 / \sqrt{N} \ll 1 / \sqrt{k}$
     uniformly for $N \ge 1$ and $p \ge 2$. Since for fixed compact $\mathcal{K}$ we have
     $1 / \sqrt{k} \le 1 / k^{1 / p}$ for $p \ge 2$, and on $\mathcal{D}$ the bound
     $\|\sqrt{r_{k,\mathrm{diag}}}\|_{p,\mathcal{D}} \ll k^{1/4 - 1/(2p)}$
     (`lpNormOn_sqrt_covarDiag_fd_le`) gives $k^{1/4 - 1/(2p)} / \sqrt{k} = k^{-1/4 - 1/(2p)} \le
     k^{1/4 - 3/(2p)}$ for all $p \ge 2$, both parts of `\label{thm:expectationlpnorm}` hold
     verbatim for all $p \ge 2$ with the paper's displayed half-integer factor as well
     (`thm_expectation_lpNorm_compact_sourceGamma` in `CompactSupremum.lean` and
     `thm_expectation_lpNorm_global_sourceGamma` in `GlobalSupremum.lean`).

### 3. Large-Weight Threshold in `\label{prop:nearthecusp}` (iii)

1. **Exact source location**: `random_mod_forms_sup24b.tex`,
   Section 4.1 (`\label{prop:nearthecusp}` (iii), lines 734–740) and its proof in Section 4.3
   (lines 953–960, 969–974):
   - `\label{thm:nearthecusp}` (iii) explicitly states the lower bound $R_k(z, z) \gg \dots$
     *"For $k$ sufficiently large"*.
   - In `\label{prop:nearthecusp}` (iii), the same lower bound for $r_k(z, z) = \mathbb{E}[|h_k(z)|^2]$
     is stated without the large-weight threshold hypothesis $k \ge k_0$.

2. **Mathematical discrepancy**: Every level-one modular form (and cusp form) $f \in S_k$ of weight
   $k \equiv 2 \pmod 4$ satisfies $f(i) = (f |_k S)(i) = i^{-k} f(i) = -f(i)$, hence $f(i) = 0$ and
   $r_k(i, i) = 0$. At $k = 26 \equiv 2 \pmod 4$ ($N_{26} = 1$, $z = i \in \mathcal{D}$, $y = 1$),
   $z = i$ satisfies both inequalities of the high-cusp branch of `\label{prop:nearthecusp}` (iii):
   $$\frac{\sqrt{26}}{12 \pi} < 1 < \frac{26}{2 \pi}, \qquad \left|\frac{25}{4 \pi} - 2\right| = \left|\frac{25 - 8 \pi}{4 \pi}\right| \le \frac{5}{12 \pi} = \frac{\sqrt{25}}{12 \pi}.$$
   Yet $r_{26}(i, i) = 0$, whereas the stated lower bound is $c \cdot 1 / \sqrt{26} > 0$.

3. **Compiling Lean counterexample and sharp theorems**:
   - `Papers.arxiv_2508_16813.covarKernel_I_eq_zero_of_mod_four` (`GlobalSupremum.lean`): proves
     $r_k(i, i) = 0$ whenever $k \equiv 2 \pmod 4$.
   - `Papers.arxiv_2508_16813.not_prop_nearthecusp_iii_high_without_threshold`
     (`GlobalSupremum.lean`): proves that no $c > 0$ can satisfy the high-cusp lower bound of
     `\label{prop:nearthecusp}` (iii) uniformly over all even $k \ge 12$ ($k \ne 14$) down to
     $k = 26$.
   - `Papers.arxiv_2508_16813.prop_nearthecusp_iii_high` (`BergmanCusp.lean`): proves the sharp
     high-cusp variance lower bound for all even $k \ge k_0$ ($k_0 \ge 12$ sufficiently large),
     matching `\label{thm:nearthecusp}` (iii). All downstream uses (`exists_fd_covarKernel_ge_mul_sqrt`
     and `thm_global_sup_expectation_lower`) handle the finite range $12 \le k < k_0$ separately and
     hold unconditionally for all even $k \ge 12$ ($k \ne 14$).
