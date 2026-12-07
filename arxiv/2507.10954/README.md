# Extension of a Complete Monotonicity Theorem with Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Zhen-Hang Yang,
*Extension of a complete monotonicity theorem with applications* (`arXiv:2507.10954v1`,
dated 2025-07-15).

## Source & Attribution

- **Title**: *Extension of a complete monotonicity theorem with applications*
- **Author(s)**: Zhen-Hang Yang
- **Copyright**: Copyright © 2025 Zhen-Hang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10954 (`arXiv:2507.10954v1`, version formalized: `arXiv:2507.10954v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
mathematical remarks in Sections 1–5 of the compiled preprint (`arXiv:2507.10954v1`), proved
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms and no external megatheorems. All results are built inside
`namespace Papers.arxiv_2507_10954` on canonical shared upstream carriers:

* Complete monotonicity and Laplace representation: `TauCeti.IsCompletelyMonotoneOnIoi`,
  `TauCeti.RepresentsLaplaceOnIoi` (`TauCeti.Analysis.CompletelyMonotone`).
* Majorization: `TauCeti.MajorizedBy`, `TauCeti.WeaklySubmajorizedBy`
  (`PaperLib.Analysis.Convex.{Majorization,StrictMajorization}`).
* Logarithmic concavity and convexity: `Convex.LogConcaveOn`, `Convex.LogConvexOn`
  (`PaperLib.Analysis.Convex.{LogConcave,LogConvex}`).
* Polygamma and digamma: `Real.polygamma`, `Real.digamma`
  (`PaperLib.Analysis.SpecialFunctions.Polygamma`, `TauCeti.Analysis.SpecialFunctions.Gamma.Real`).
* Hurwitz zeta, Lerch zeta, Riemann zeta, and Bernoulli numbers: `HurwitzZeta.hurwitzZeta`,
  `riemannZeta`, `bernoulli`
  (`Mathlib.NumberTheory.{LSeries.HurwitzZeta,LSeries.RiemannZeta,Bernoulli}`) and
  `LerchZeta.lerchZeta` (`PaperLib.NumberTheory.LSeries.LerchZeta`).
* Alternating Hurwitz zeta, Dirichlet eta, Dirichlet beta, and Euler numbers:
  `LerchZeta.alternatingHurwitzZeta` (`PaperLib.NumberTheory.LSeries.LerchSpecialValues`),
  `dirichletEta`, `DirichletBeta.dirichletBeta`, `eulerNumber`, `eulerFun`, `Polynomial.euler`
  (`PaperLib.NumberTheory.{DirichletEta,DirichletBeta,BernoulliPolynomial.EulerPolynomial}`).
* Tricomi confluent hypergeometric function: `Real.kummerU` / `Complex.kummerU`
  (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.{KummerU,ConfluentAsymptotics}`).
* Gaussian Mills ratio and standard normal tail/PDF: `ProbabilityTheory.millsRatio`,
  `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.gaussianPDFReal`
  (`PaperLib.Probability.GaussianTail.MillsRatio`).

## Formalization Notes

### Formalization Design Choices

* **Laplace measurability and real-order hypotheses**: In Theorem 1 (`ExtensionTheorem.lean`),
  measurability of `f` on `(0, ∞)` is deduced automatically (`aeStronglyMeasurable_of_integrableOn_rpow_mul_exp`)
  from the assumed Laplace integrability on the nonempty interval `I` (requiring an explicit
  integrability hypothesis for all `p ∈ I` and `x > 0`, as stated in Theorem 1 condition (1)).
* **Conditional convergence of alternating Hurwitz zeta**: In Section 4.2 (`AltHurwitzZetaApp.lean`),
  `altHurwitzZeta p x` is defined via the canonical `PaperLib` carrier
  `(LerchZeta.alternatingHurwitzZeta (p : ℂ) x).re`
  (`PaperLib.NumberTheory.LSeries.LerchSpecialValues`), whose partial-sum convergence
  (`LerchZeta.tendsto_sum_alternatingHurwitzZeta_of_re_pos`) holds across the entire
  conditionally convergent strip `0 < p ≤ 1` (including `p = 1`, where
  `altHurwitzZeta 1 1 = Real.log 2` and `(DirichletBeta.dirichletBeta 1).re = Real.pi / 4`), and
  agrees with the unconditional `tsum` (`altHurwitzZeta_eq_tsum`) for `p > 1`.
* **Corollary 3 reciprocal Riemann zeta inequality (`DirichletLambdaApp.lean`)**: The midpoint
  convexity step in Section 4.1 (lines 868–874) naturally produces the sharper bound
  `inv_riemannZeta_add_ineq_sharp` (`1 / ζ(p + q) < α / ζ(p) + β / ζ(p + 2q)`), from which
  the stated Corollary 3 inequality `inv_riemannZeta_add_ineq`
  (`1 / ζ(p + q) < α / ζ(p + 2q) + β / ζ(p)`) follows via `α > β` and `ζ(p) > ζ(p + 2q) > 0`.
* **Unconditional resolution of the Section 4.4 half-Gamma conjecture (`MillsRatioApp.lean`)**:
  At the end of Section 4.4 (Remark 10, lines 1481–1485), the author conjectured that
  `p ↦ R_p(x) / Γ(p / 2 + 1 / 2)` is log-convex on `(-1, ∞)` for fixed `x > 0`.
  `strictLogConvexOnSet_millsRatioOrder_div_gamma_half` proves this conjecture unconditionally in
  full generality (strict log-convexity on `(-1, ∞)`) by rewriting `R_p(x)` via `u = t ^ 2` into
  the Laplace moment of `exp (-x * sqrt u)` at `1 / 2` and applying `theorem1_strictLogConvex_neg`;
  `millsRatioOrder_yang_tian_bounds` deduces Eq. `(4.17)` from it directly.

### Source Statement Discrepancies and Repairs (`arXiv:2507.10954v1`)

The seven minor statement discrepancies below occur in active compiled TeX of
`An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`, preceding `\end{document}` at line 1690). For each item, this repository
commits both an explicit compiling counterexample in `namespace Papers.arxiv_2507_10954` and the
sharp repaired formalization covering all downstream results:

1. **Strictness of the reduced pairs in Lemma 1 (`\label{L-p,qn*,p,q2'}`, Section 1 `lines 126–137`, Section 2 `lines 279–322, 363`)**:
   Section 1 defines majorization `p ≺ q` strictly (`p ≠ q`), under which Lemma 1 concludes that
   both reduced pairs `(p*, q*)` and `(p', q')` satisfy majorization (and `line 363` writes
   `q_k - p_1 > 0`). However, even when `StrictAntitoneMajorized p q` and `q_k ≥ p_1 ≥ q_{k+1}`
   hold, either reduced pair can collapse to equality: for `p = (3, 2, 1)` and `q = (4, 1, 1)` at
   0-based `k = 0`, `p* = (2, 1) = q*`, while for `p = (3, 2, 1)` and `q = (3, 3, 0)` at `k = 0`,
   `p' = (3, 3) = q'` and `q_1 - p_1 = 0`. Disproved in
   `not_both_strictAntitoneMajorized_lemma1` (`Majorization.lean`); repaired via weak antitone
   majorization `lemma1_star_prime` together with `strict_of_ne_of_lemma1` (proving `p ≠ q`
   forces at least one reduced pair to remain strictly distinct).
2. **Index shift typo in the weighted Dirichlet lambda ratio (Section 4.1 `lines 797, 803–804`)**:
   The numerator of the second shift ratio is printed as `((p + r - 1) λ(p + r + 1)) / ((p - 1) λ(p))`
   instead of `((p + r - 1) λ(p + r)) / ((p - 1) λ(p))`. At `r = 1 / 20`, the printed quotient
   tends to `1` as `p → ∞` yet evaluates strictly below `1` at `p = 2`, so it is not antitone on
   `(1, ∞)`. Disproved in `not_antitoneOn_sub_one_mul_dirichletLambda_add_one_div_shift`
   (`DirichletLambdaApp.lean`); repaired in `strictAntiOn_sub_one_mul_dirichletLambda_div_shift`,
   `tendsto_sub_one_mul_dirichletLambda_div_shift_atTop`, and `dirichletLambda_ratio_bounds`.
3. **Iterated derivative sign exponent `(-1)^{p - 1}` for Nielsen's beta and the Mills ratio (Section 4.2 `lines 884–885`; Section 4.4 `line 1294`)**:
   `Lines 884–885` write `β_p(x) = (-1)^{p - 1} β^{(p)}(x)` for `p ∈ ℕ` and `line 1294` writes
   `(-1)^{p - 1} R^{(p)}(x) = R_p(x)` for `p ∈ ℕ_0` (later written with the true sign `(-1)^n` in
   Remark 8, `line 1373`). Differentiating `e^{-xt}` `m` times yields `(-1)^m`, so `(-1)^{m - 1}`
   has the wrong sign for every `m ≥ 1, x > 0` (and for `R_m` at `m = 0`). Disproved in
   `not_neg_one_pow_sub_one_iteratedDeriv_nielsenBeta` (`AltHurwitzZetaApp.lean`) and
   `not_neg_one_pow_sub_one_iteratedDeriv_millsRatio` (`MillsRatioApp.lean`); repaired in
   `neg_one_pow_iteratedDeriv_nielsenBeta` and `neg_one_pow_iteratedDeriv_millsRatio`.
4. **Missing minus sign in the critical exponent `θ_0` (Section 4.2 `lines 935–939`)**:
   `Lines 938–939` write `θ_0 = t_0^2 e^{t_0} / (e^{t_0} + 1)^2 = -0.439 228...`, omitting the
   leading minus sign on the fraction (while `line 936` writes `θ ≤ -θ_0` and Proposition 3
   `lines 960–964` uses `θ ≤ θ_0 = -0.439 228...`). The unsigned fraction is strictly positive, so
   `θ = 0` would satisfy `θ ≤ t_0^2 e^{t_0} / (e^{t_0} + 1)^2` while failing kernel log-convexity
   on `(0, ∞)` and upper complete monotonicity in Proposition 3. Disproved in
   `pos_tZero_sq_mul_exp_div_sq_and_not_logConvex_zero` (`AltHurwitzZetaApp.lean`); repaired via
   `thetaZero` (`-(tZero ^ 2 * Real.exp tZero / (Real.exp tZero + 1) ^ 2)`) and
   `logConvexOnIoi_rpow_div_one_add_exp_iff`.
5. **Sign typo in the exponent relating `β(p)` and `ζ*(p, 1/2)` (Section 4.2 `line 1061`)**:
   `Line 1061` writes `2^p ζ*(p, 1/2) = β(p)` instead of `2^{-p} ζ*(p, 1/2) = β(p)` (used in
   `lines 1081–1082`, Remark 7, and Corollary 5); at `p = 1`, `2^1 ζ*(1, 1/2) = π ≠ π / 4 = β(1)`.
   Disproved in `two_rpow_mul_altHurwitzZeta_half_ne_dirichletBeta_one` (`DirichletBetaEulerApp.lean`);
   repaired in `dirichletBeta_re_eq_half_rpow_mul` and `dirichletBeta_eq_hurwitzZeta_diff`.
6. **Strict inequalities at `n = 1` in Corollary 5 (Section 4.2 `lines 1122–1132`)**:
   Corollary 5 states strict inequalities
   `(8 / π^2) n(2n - 1) < |E_{2n}| / |E_{2n - 2}| < n(2n - 1)` and
   `(1 / 15)(4n + 1)(4n - 1) < |E_{2n}| / |E_{2n - 2}| < (1 / π^2)(4n + 1)(4n - 1)` for all
   `n ≥ 1`. At `n = 1`, `|E_2| / |E_0| = 1 = 1 * (2 * 1 - 1) = (1 / 15)(4 * 1 + 1)(4 * 1 - 1)`,
   so both inner strict inequalities become equalities at `n = 1`. Disproved in
   `not_eulerNumber_ratio_strict_one` (`DirichletBetaEulerApp.lean`); repaired in
   `eulerNumber_ratio_bounds_ge_two` (all four strict bounds for `n ≥ 2`) and
   `eulerNumber_ratio_bounds_ge_one` (outer strict bounds and non-strict `≤` inner bounds for
   `n ≥ 1`).
7. **Parameter domain `(-a, ∞)` in Proposition 5(i) and Corollary 6(i) when `a - b + 1 > 0` (Section 4.3 `lines 1216–1236, 1259–1264`)**:
   Under `a > 0`, `b > 1`, and `a - b + 1 > 0`, both statements place parameters in `(-a, ∞)`.
   Because `-a < 1 - b`, on the nonempty subinterval `(-a, 1 - b] ⊂ (-a, ∞)` one has
   `b + p - 1 ≤ 0`, violating Theorem 1's lower threshold `2 - b < 1 + min(p_n, q_n)`. At
   `a = 3, b = 2`, `p = (-3/2, -3/2)`, `q = (-1/2, -5/2)` gives `λ_2* = 9` while the ratio at
   `x = 1` is `< 1`, and `p = -3/2` gives `(Γ(3 + p) / Γ(2 + p - 1)) U(3 + p, 2 + p, 1) < 0`.
   Disproved in `not_prop_tricomi_part1_on_Ioi_neg_a` and `not_cor_tricomi_part1_on_Ioi_neg_a`
   (`TricomiApp.lean`); repaired on the sharp domain `(max (-a) (1 - b), ∞)` in
   `prop_tricomi_part1_pos` and `strictLogConcaveOnSet_gamma_div_gamma_mul_tricomiU` (which
   reduces to `(-a, ∞)` when `a - b + 1 < 0`, proved in `prop_tricomi_part1_neg` and
   `strictLogConvexOnSet_gamma_div_gamma_mul_tricomiU`).

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Majorization.lean` | Sections 1, 2, 3, 5 | `AntitoneMajorized`, `StrictAntitoneMajorized`, `antitoneMajorized_iff_majorizedBy`, `starLeft`, `starRight`, `primeLeft`, `primeRight`, `lemma1_star_prime`, `exists_lemma1_step`, `strict_of_ne_of_lemma1`, `lemma2_crit_step`, `lemma2_crit`, `prod_sub_prod_decomp`, `hardyLittlewoodPolya_ineq`, `hardyLittlewoodPolya_of_majorizedBy`, `not_both_strictAntitoneMajorized_lemma1` |
| `LaplaceBase.lean` | Sections 1, 4 | `laplaceMoment`, `mathcalD`, `lambdaTheta`, `StrictLogConcaveOnIoi`, `StrictLogConvexOnIoi`, `StrictLogConvexOnSet`, `StrictLogConcaveOnSet`, `isCompletelyMonotoneOnIoi_laplaceMoment`, `laplaceMoment_pos` |
| `TwoVarBase.lean` | Sections 1, 3 (`n = 2`) | `base_case_logConcave`, `base_case_strictLogConcave_pos`, `base_case_logConvex`, `base_case_strictLogConvex_neg`, `base_case_one`, `base_case_one_neg` |
| `ExtensionTheorem.lean` | Sections 1, 3 | `scaledMoment`, `theorem1_logConcave`, `theorem1_strictLogConcave_pos`, `theorem1_logConvex`, `theorem1_strictLogConvex_neg`, `neg_one_pow_iteratedDeriv_laplaceMoment`, `theorem0_logConcave`, `theorem0_logConvex`, `remark_T1_one_cm`, `remark_T1_one_neg`, `tendsto_lambdaTheta_atBot`, `exists_theorem1_strictLogConcave_witness` |
| `HurwitzZetaApp.lean` | Section 4.1 (part 1) | `extendedPolygamma`, `extendedPolygamma_natCast_eq`, `hurwitzZeta`, `hurwitzZeta_eq_mathlib_re`, `hurwitzZeta_eq_lerchZeta_zero_re`, `hurwitzZeta_one_eq_riemannZeta`, `prop_extendedPolygamma_cm_lower`, `prop_extendedPolygamma_cm_upper`, `prop_extendedPolygamma_ratio_bounds`, `prop_hurwitzZeta_cm_lower`, `prop_hurwitzZeta_cm_upper`, `prop_hurwitzZeta_ratio_bounds`, `hurwitzZeta_turan_bounds`, `strictLogConvexOnSet_hurwitzZeta`, `strictLogConcaveOnSet_sub_one_mul_hurwitzZeta` |
| `DirichletLambdaApp.lean` | Section 4.1 (part 2) | `dirichletLambda`, `dirichletLambda_eq_tsum`, `dirichletLambda_eq_riemannZeta`, `strictMonoOn_dirichletLambda_div_shift`, `strictAntiOn_sub_one_mul_dirichletLambda_div_shift`, `dirichletLambda_ratio_bounds`, `riemannZeta_ratio_bounds`, `bernoulli_ratio_bounds`, `inv_riemannZeta_add_ineq_sharp`, `inv_riemannZeta_add_ineq`, `not_antitoneOn_sub_one_mul_dirichletLambda_add_one_div_shift` |
| `AltHurwitzZetaApp.lean` | Section 4.2 (part 1) | `nielsenBeta`, `nielsenBeta_zero_eq_digamma`, `neg_one_pow_iteratedDeriv_nielsenBeta`, `altHurwitzZeta`, `tZero`, `thetaZero`, `prop_nielsenBeta_cm_lower`, `prop_nielsenBeta_cm_upper`, `prop_nielsenBeta_ratio_bounds`, `prop_altHurwitzZeta_cm_lower`, `prop_altHurwitzZeta_cm_upper`, `prop_altHurwitzZeta_ratio_bounds`, `altHurwitzZeta_turan_bounds`, `strictLogConcaveOnSet_altHurwitzZeta`, `strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta`, `not_neg_one_pow_sub_one_iteratedDeriv_nielsenBeta`, `pos_tZero_sq_mul_exp_div_sq_and_not_logConvex_zero` |
| `DirichletBetaEulerApp.lean` | Section 4.2 (part 2) | `altHurwitzZeta_one_eq_dirichletEta`, `dirichletBeta_re_eq_half_rpow_mul`, `dirichletBeta_eq_hurwitzZeta_diff`, `strictLogConcaveOnSet_dirichletEta`, `strictLogConvexOnSet_gamma_div_gamma_mul_dirichletEta`, `strictLogConcaveOnSet_dirichletBeta`, `dirichletBeta_odd_eq_eulerNumber`, `eulerNumber_ratio_bounds_ge_two`, `eulerNumber_ratio_bounds_ge_one`, `two_rpow_mul_altHurwitzZeta_half_ne_dirichletBeta_one`, `not_eulerNumber_ratio_strict_one` |
| `TricomiApp.lean` | Section 4.3 | `tricomiU`, `kummerU_ofReal_eq_tricomiU`, `tricomiMoment_eq_gamma_div_gamma_mul_tricomiU`, `neg_one_pow_iteratedDeriv_tricomiU`, `mathcalU`, `tricomiLambdaStar`, `prop_tricomi_part1_pos`, `prop_tricomi_part1_neg`, `prop_tricomi_part2_pos`, `prop_tricomi_part2_neg`, `strictLogConvexOnSet_tricomiU`, `strictLogConcaveOnSet_tricomiU`, `strictLogConcaveOnSet_gamma_div_gamma_mul_tricomiU`, `strictLogConvexOnSet_gamma_div_gamma_mul_tricomiU`, `not_prop_tricomi_part1_on_Ioi_neg_a`, `not_cor_tricomi_part1_on_Ioi_neg_a` |
| `MillsRatioApp.lean` | Section 4.4 | `millsRatioOrder`, `millsRatioOrder_zero_eq_millsRatio`, `neg_one_pow_iteratedDeriv_millsRatio`, `hasSum_millsRatioOrder_powerSeries`, `abs_millsRatioOrder_sub_asymptoticSum_le`, `millsRatioOrder_sub_asymptoticSum_isLittleO`, `prop_millsRatioOrder_cm_lower`, `prop_millsRatioOrder_cm_upper`, `prop_millsRatioOrder_ratio_bounds`, `millsRatioOrder_baricz_bounds`, `strictLogConvexOnSet_millsRatioOrder`, `strictLogConcaveOnSet_millsRatioOrder_div_gamma`, `strictLogConvexOnSet_millsRatioOrder_div_gamma_half`, `millsRatioOrder_yang_tian_bounds`, `not_neg_one_pow_sub_one_iteratedDeriv_millsRatio` |
| `Papers.arxiv_2507_10954` | Umbrella | Re-exports all ten modules above |

## Main Results

1. **Extension of the Complete Monotonicity Theorem (`ExtensionTheorem.lean`)**: For `n ≥ 2`, real
   majorized tuples `p ≺ q` in a convex interval `I`, and `θ < 1 + min (p_{n-1}) (q_{n-1})`, if
   `t ↦ t ^ θ * f(t)` is log-concave (resp. log-convex) on `(0, ∞)`, then
   `x ↦ ±(∏ j, F_{p_j}(x) - λ_n^{[θ]} ∏ j, F_{q_j}(x))` is completely monotone on `(0, ∞)`
   (`theorem1_logConcave`, `theorem1_logConvex`), with strict positivity/negativity when `p ≠ q`
   (`theorem1_strictLogConcave_pos`, `theorem1_strictLogConvex_neg`), unconditional `λ = 1`
   complete monotonicity (`remark_T1_one_cm`), and asymptotic limit `λ_n^{[θ]} → 1` as
   `θ → -∞` (`tendsto_lambdaTheta_atBot`).
2. **Inductive Majorization & Hardy–Littlewood–Pólya Inequality (`Majorization.lean`)**: Vector
   decomposition (`lemma1_star_prime`, `exists_lemma1_step`), closure criterion (`lemma2_crit`),
   and new inductive proof of the Hardy–Littlewood–Pólya inequality (`hardyLittlewoodPolya_ineq`).
3. **Hurwitz Zeta, Dirichlet Lambda, Riemann Zeta, and Bernoulli Numbers (`HurwitzZetaApp.lean`,
   `DirichletLambdaApp.lean`)**: Sharp complete monotonicity and ratio bounds for extended
   polygamma (`prop_extendedPolygamma_*`), Hurwitz zeta (`prop_hurwitzZeta_*`), Turán
   inequalities (`hurwitzZeta_turan_bounds`), log-convexity/concavity of `ζ(p, x)` and
   `(p - 1)ζ(p, x)`, Riemann zeta and even Bernoulli ratios (`riemannZeta_ratio_bounds`,
   `bernoulli_ratio_bounds`), and reciprocal zeta convexity (`inv_riemannZeta_add_ineq`).
4. **Alternating Hurwitz Zeta, Dirichlet Eta/Beta, and Euler Numbers (`AltHurwitzZetaApp.lean`,
   `DirichletBetaEulerApp.lean`)**: Complete monotonicity and sharp ratio bounds for Nielsen's
   `β_p` and `ζ*(p, x)` with sharp exponent `θ_0 ≈ -0.439228` (`prop_nielsenBeta_*`,
   `prop_altHurwitzZeta_*`), log-concavity of Dirichlet `η` and `β`, exact formula for `β(2n + 1)`
   via Euler numbers (`dirichletBeta_odd_eq_eulerNumber`), and ratios of neighboring even Euler
   numbers (`eulerNumber_ratio_bounds_ge_two`, `eulerNumber_ratio_bounds_ge_one`).
5. **Tricomi Confluent Hypergeometric Function (`TricomiApp.lean`)**: Complete monotonicity and
   sharp ratio bounds across both sign regimes of `a - b + 1` (`prop_tricomi_part1_*`,
   `prop_tricomi_part2_*`) and parameter log-convexity/concavity on `(max (-a) (1 - b), ∞)`.
6. **Mills Ratio of Order `p` (`MillsRatioApp.lean`)**: Convergent power series and all-order
   Poincaré asymptotic expansion (`hasSum_millsRatioOrder_powerSeries`,
   `abs_millsRatioOrder_sub_asymptoticSum_le`), complete monotonicity and Baricz Turán bounds
   (`prop_millsRatioOrder_*`, `millsRatioOrder_baricz_bounds`), unconditional proof of the
   half-Gamma log-convexity conjecture (`strictLogConvexOnSet_millsRatioOrder_div_gamma_half`),
   and the Yang–Tian bounds (`millsRatioOrder_yang_tian_bounds`).
