# Composite Binary Hypothesis Testing under Neyman-Pearson Framework (`arXiv:2505.17851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This formalization establishes in Lean 4, **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), that the literal exact-realization claims of **Lemma 12**,
**Theorem 3**, and **Corollary 4** in `arXiv:2505.17851v1` do not hold
(`Papers.arxiv_2505_17851.not_isSupportPointSignedMeasure_half_unitGaussian`,
`Papers.arxiv_2505_17851.not_exists_genBayesRule_half_unitGaussian`,
`Papers.arxiv_2505_17851.not_exists_detGenBayesRule_half_unitGaussian`) and replaces them with
sharp uniform-density and finite-parameter-space repairs, while proving all structural,
exponential-family, concrete-model, and optimization theorems of Sections IV–VI independently
and unconditionally.

## Source & Attribution

- **Title**: *Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson Framework*
- **Author(s)**: Yanglei Song, Berkan Dulek, Sinan Gezici
- **Copyright**: Copyright © 2025 Yanglei Song, Berkan Dulek, Sinan Gezici (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17851 (`arXiv:2505.17851v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The items below document mathematical discrepancies and statement refinements identified while
formalizing Yanglei Song, Berkan Dulek, and Sinan Gezici, *"Optimal Decision Rules for Composite
Binary Hypothesis Testing under Neyman-Pearson Framework"*, `arXiv:2505.17851v1`
(`arXiv_SongDulekGezici.tex`). Every counterexample and repair is
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Weak-$*$ cancellation in Lemma 12 (Appendix B, `arXiv_SongDulekGezici.tex:976-978`,
   proof at `arXiv_SongDulekGezici.tex:994`) and literal
   Theorem 3 (Section III-B, `arXiv_SongDulekGezici.tex:219-222`)
   and Corollary 4 (Section III-B, `arXiv_SongDulekGezici.tex:248-258`),
   `arXiv:2505.17851v1`**:
   - *Discrepancy*: The proof of Lemma 12 (`arXiv_SongDulekGezici.tex:994`) normalizes signed Radon
     support measures $\nu_n$ on $\Theta$ to $|\nu_n| = 1$, applies Prohorov's theorem separately
     to $\nu_n^+$ and $\nu_n^-$, and cites the Portmanteau theorem to deduce $|\nu_\infty| = 1$ for
     the weak-$*$ limit $\nu_\infty = \nu_\infty^+ - \nu_\infty^-$. Because total variation is only
     weakly-$*$ lower semicontinuous and positive/negative parts can coalesce onto the same limit
     points, $\nu_\infty$ can vanish identically. In
     `Papers/arxiv_2505_17851/GeneralCounterexample.lean`,
     `collapseRadonMeasure n = (1/2) (\delta_{1/(n+1)} - \delta_0)` on $[0, 1]$ satisfies
     `‖collapseRadonMeasure n‖ = 1` (`norm_collapseRadonMeasure`), while both Jordan parts converge
     weakly-$*$ to `(1/2) \delta_0` (`collapseRadonMeasure_parts_norm_and_weakStar`) so
     `collapseRadonMeasure n` converges weakly-$*$ to `0` (`Papers.arxiv_2505_17851.tendsto_collapseRadonMeasure_weakStar`,
     `weakStar_limit_collapseRadonMeasure_unique`).
   - *Counterexamples to literal claims*: In the unit-variance Gaussian location model
     $N(\theta, 1)$ over $\Theta = [-1, 1]$ (satisfying all standing and local hypotheses of
     Lemma 12, Theorem 3, and Corollary 4, verified by `Papers.arxiv_2505_17851.isDensityFamily_unitGaussian`,
     `Papers.arxiv_2505_17851.hasTVContinuousMutuallyAbsCont_unitGaussian`,
     `Papers.arxiv_2505_17851.interior_powerSetContinuous_unitGaussian_eq_empty`,
     `Papers.arxiv_2505_17851.halfPowerMap_mem_powerSetContinuous_unitGaussian`, and
     the zero-probability boundary condition of Equation (3) via
     `Papers.arxiv_2505_17851.volume_genBayesBoundary_unitGaussian_eq_zero`), the constant power function $p \equiv 1/2$
     is not a signed-measure support point of $\mathcal{P}$ and cannot be realized by any
     (randomized or deterministic) generalized Bayes rule with mutually singular probability
     priors $\pi^+ \perp \pi^-$:
     - `Papers.arxiv_2505_17851.not_isSupportPointSignedMeasure_half_unitGaussian` (Lemma 12,
       `arXiv_SongDulekGezici.tex:976-978`);
     - `Papers.arxiv_2505_17851.not_exists_genBayesRule_half_unitGaussian` (Theorem 3,
       `arXiv_SongDulekGezici.tex:219-222`);
     - `Papers.arxiv_2505_17851.not_exists_detGenBayesRule_half_unitGaussian` (Corollary 4,
       `arXiv_SongDulekGezici.tex:248-258`).
   - *Repairs*: `Papers/arxiv_2505_17851/StructuralResults.lean` replaces the literal exact-realization
     claims in Section III with:
     1. Exact realization for support points (`realized_by_genBayesRule_of_isSupportPointSignedMeasure`,
        `realized_by_detGenBayesRule_of_isSupportPointSignedMeasure`) and for finite nontrivial $\Theta$
        (`realized_by_genBayesRule_of_finite`, `realized_by_detGenBayesRule_of_finite`);
     2. Uniform density in $C(\Theta, \mathbb{R})$ of (randomized and deterministic) generalized
        Bayes rules inside $\mathcal{P}$ whenever $\mathrm{int}(\mathcal{P}) = \emptyset$
        (`dense_genBayesRule_powerSetContinuous`, `dense_detGenBayesRule_powerSetContinuous`),
        via Bishop–Phelps (`PaperLib.Analysis.LocallyConvex.BishopPhelps`).
   - *Independence of Sections IV–VI*: Subsequent results in Sections IV–VI (Theorems 5, 8, 9, 10, 11; Corollaries
     6, 7; and all Section IV–VI examples) are logically independent of Lemma 12, Theorem 3, and Corollary 4
     and are proved unconditionally in Lean 4 under standard Lean axioms.

2. **Monotonicity parameter condition for prospect weighting $\omega_v$
   (Equation (5), `arXiv_SongDulekGezici.tex:293`–`304`, `arXiv:2505.17851v1`)**:
   - *Discrepancy*: The prose (`arXiv_SongDulekGezici.tex:298`) states that
     $\omega_v(t) = t^v / (t^v + (1-t)^v)^{1/v}$ satisfies Assumption 3 (`g'(t) > 0` on `(0, 1)`)
     for every $v > 0$. This fails for sufficiently small $v > 0$ (specifically $v \le v_0 \approx 0.2791$);
     `Papers.arxiv_2505_17851.deriv_prospectWeight_one_fifth_neg` and
     `Papers.arxiv_2505_17851.not_hasPosDerivOnOpenUnit_prospectWeight_one_fifth` in
     `Papers/arxiv_2505_17851/Defs.lean` refute monotonicity at $v = 1/5$, $t = 1/21$.
   - *Repair*: `hasPosDerivOnOpenUnit_prospectWeight_iff` establishes the sharp necessary and
     sufficient condition $v \ge 1 \lor (1 - v)^{2 - v} < v^{1 - 2v}$, and
     `hasPosDerivOnOpenUnit_prospectWeight_of_half_le` proves it holds for all $v \ge 1/2$
     (covering $v = 0.69$ used in Sections IV-B and IV-C).

3. **Strict interval separation $\ell < u$ when $T$ has atoms
   (Corollary 6 at `arXiv_SongDulekGezici.tex:421`,
   Theorem 9 at `arXiv_SongDulekGezici.tex:690`,
   Theorem 11 at `arXiv_SongDulekGezici.tex:775`,
   `arXiv:2505.17851v1`)**:
   - *Discrepancy*: The first parts of Corollary 6, Theorem 9, and Theorem 11 assert strict
     inequality $-\infty \le \ell < u \le \infty$ without ruling out point masses of $T$ under
     $\mu$ (Theorem 11 assumes only that $T$ takes more than two values). On
     `atomGaussianMeasure := volume + 100 • Measure.dirac 0` with $T = \mathrm{id}$,
     $\Theta = [-1, 1]$, $\alpha = 1/10$, and $g = \mathrm{id}$, `T` takes uncountably many values
     with positive measure (`atomGaussian_standing_hypotheses`), yet the optimal rule collapses to
     $\ell = u = 0$, strictly outperforming every two-sided rule with $\ell < u$:
     - `Papers.arxiv_2505_17851.not_strict_lt_twoSidedStatRule_simpleNull_atom` (Corollary 6);
     - `Papers.arxiv_2505_17851.not_strict_lt_twoSidedStatRule_compositeAvg_atom` (Theorem 9);
     - `Papers.arxiv_2505_17851.not_strict_lt_twoSidedStatRule_compositeSup_atom` (Theorem 11).
   - *Repairs*: The general randomized statements hold with weak inequality $\ell \le u$
     (`simpleNull_convex_suffStat`, `compositeAvg_exponentialFamily`,
     `compositeSup_exponentialFamily`), while strict separation $\ell < u$ and deterministic
     rejection hold under atomlessness $\forall c,\ \mu(\{y \mid T(y) = c\}) = 0$
     (`simpleNull_convex_suffStat_det`, `compositeAvg_exponentialFamily_det`,
     `compositeSup_exponentialFamily_det`).

4. **Section IV-B parenthesization and $\beta = 1$ symmetry justification
   (`arXiv_SongDulekGezici.tex:504`,
   `arXiv_SongDulekGezici.tex:544`, `arXiv:2505.17851v1`)**:
   - *Discrepancy*: `arXiv_SongDulekGezici.tex:504` omits a closing parenthesis in the quantile
     argument: `\Phi(\Phi^{-1}(1 - (\alpha - \Phi(\ell)) - \theta)` should read
     `\Phi(\Phi^{-1}(1 - (\alpha - \Phi(\ell))) - \theta)` (reflected in
     `powerFun_normalTwoSidedRule` in `SimpleNullNormalExample.lean`). In addition,
     `arXiv_SongDulekGezici.tex:544` invokes symmetry at $\beta = 1$ ($v = 0.69$, $\alpha = 0.1$)
     without proving concavity of $\omega_{0.69}$ on the realized power range (globally
     $\omega_{0.69}$ is inverse-S-shaped).
   - *Repair*: `normal_powerFun_le_two_fifths_of_size_one_tenth` proves the Neyman–Pearson bound
     $p(\theta; \delta) \le 2/5$ on $[-1, 1]$ for every size-$0.1$ test, and
     `strictConcaveOn_prospectWeight_69_100` (`ProspectConcavity.lean`) establishes strict
     concavity of $\omega_{0.69}$ on $[0, 2/5]$, yielding `normalSimple_beta_one_symm_optimal`.

5. **Section IV-C Table 2 numerical boundary weights at $\beta = 1$
   (`arXiv_SongDulekGezici.tex:592`–`593`, `arXiv:2505.17851v1`)**:
   - *Discrepancy*: For $n = 10$, $\alpha = 0.09$, $v = 0.69$, and $\beta = 1$, Table 2 lists
     asymmetric numerical boundary weights $p_{\ell^*} = 0.7799$ and $p_{u^*} = 0.7792$, even though
     `arXiv_SongDulekGezici.tex:582` notes $p_{\ell^*} = p_{u^*}$.
   - *Repair*: `binomialSimple_beta_one_symm_optimal` (`SimpleNullExamples.lean`) proves that
     every optimal rule is reflection-symmetric ($\delta^*(y) = \delta^*(10 - y)$) and uniquely
     identifies the optimal parameters as
     $\ell^* = 2$, $u^* = 8$, and $p_{\ell^*} = p_{u^*} = 3508 / 4500 = 877 / 1125 \approx 0.7796$.

6. **Section V-A unnormalized vs. normalized Lebesgue false-alarm level
   (`arXiv_SongDulekGezici.tex:702`–`711`, `arXiv:2505.17851v1`)**:
   - *Discrepancy*: The Section V-A example integrates $p(\theta; \delta)$ against unnormalized
     Lebesgue measure $d\theta$ over $\Theta_0 = [-0.2, 0.4]$ with constraint bound $0.1$, whereas
     Theorem 9 assumes a probability measure $\Lambda_0$ on $\Theta_0$.
   - *Repair*: Dividing by the interval mass $\mathrm{vol}([-0.2, 0.4]) = 3/5$ gives normalized
     level $\alpha = (1/10)/(3/5) = 1/6$; `normalCompositeAvg_lebesgue_exists_detTwoSided`
     (`CompositeIntegrated.lean`) proves equivalence between the normalized $\alpha = 1/6$ problem
     and the paper's unnormalized $1/10$ formulation.

## Scope and Numerical Examples

- **Sections II–III & Appendices A–B**: Problem formulation (`IsDensityFamily`, `powerFun`,
  `powerSetContinuous`), structural properties of `𝒫` (Lemma 1), generalized Bayes rules (Lemma 2
  and Remark 3), weak-$*$ collapse counterexamples & refutations of literal Lemma 12 / Theorem 3 /
  Corollary 4, sharp uniform-density & support-point / finite-`Θ` repairs, Remark 5
  exponential-family zero-probability boundaries (`expFamily_genBayesBoundary_eq_zero`), and
  Remark 6 nonempty-interior / finite-`Θ` convex combinations of at most two generalized Bayes rules.
- **Section IV & Appendices C–D**: Simple-null optimality (Theorem 5), repaired sufficient-statistic
  interval reduction `ℓ ≤ u` and atomless deterministic `ℓ < u` (Corollary 6 + atomic
  counterexamples), single-parameter exponential families (Corollary 7 and Normal, Exponential,
  Beta, Binomial, Geometric, Poisson, and i.i.d. product instantiations), Section IV-B Normal and
  Section IV-C Binomial threshold reductions + analytical `β = 1` symmetry and optimality proofs,
  and Section IV-D Neyman–Pearson and Karlin–Rubin MLR UMP reductions.
- **Sections V–VI & Appendices E–F**: Integrated and supremum composite-null optimality (Theorems
  8, 9, 10, 11; Lemmas 13–15; least-favorable measure; worst-case endpoint attainment; atomic
  counterexamples; Section V-A and VI-A Normal models), plus joint intended-domain non-vacuity
  (`normalProspect_joint_nonvacuity`).
- **Numerical tables and figures**: Numerical grid-search tables (`Table 1`, `Table 2`, `Table 3`)
  and illustrative objective plots (`Fig. 1`, `Fig. 2`) compute floating-point approximations
  outside the paper's formal proofs; we formalize the exact threshold-family reductions, closed-form
  CDF/sum power formulas, normalized Lebesgue objectives, and analytical `β = 1` symmetries (and
  replace Table 2's asymmetric `β = 1` floating-point entry with the exact rational optimum
  `877 / 1125`).

## Module Map

### Reusable Prerequisites (`PaperLib/`)

- [`PaperLib/Probability/Decision/WeakCompactness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/WeakCompactness.lean):
  Lehmann–Romano weak sequential compactness of randomized hypothesis tests on arbitrary
  $\sigma$-finite measure spaces.
- [`PaperLib/Analysis/LocallyConvex/BishopPhelps.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/LocallyConvex/BishopPhelps.lean):
  Support points of convex sets, Bishop–Phelps support-point density on real Banach spaces,
  finite-dimensional exactness, and the Hilbert-cube sharpness witness in $\ell^2(\mathbb{N})$.

### Paper Modules (`Papers.arxiv_2505_17851`)

- [`Papers/arxiv_2505_17851.lean`](Papers/arxiv_2505_17851/): umbrella export module.
- [`Defs.lean`](Papers/arxiv_2505_17851/Defs.lean): core objects, `HasTVContinuousMutuallyAbsCont`, `IsRegularUtility`,
  `prospectWeight` + sharp derivative characterization, decision rules, optimality predicates, and
  exponential family primitives.
- [`StructuralResults.lean`](Papers/arxiv_2505_17851/StructuralResults.lean): Lemma 1, Lemma 2, Remark 3, and repaired
  uniform-density and finite-parameter-space generalized Bayes realization theorems.
- [`ExponentialFamily.lean`](Papers/arxiv_2505_17851/ExponentialFamily.lean): exponential-family TV continuity,
  likelihood-ratio strict convexity, and Gaussian, Exponential, Beta, i.i.d., and Binomial families.
- [`ExponentialTilting.lean`](Papers/arxiv_2505_17851/ExponentialTilting.lean): Lemmas 13, 14, and 15 (variance comparison,
  analytic root uniqueness / strict quasiconvexity, and bounded exponential tilting).
- [`GeneralCounterexample.lean`](Papers/arxiv_2505_17851/GeneralCounterexample.lean): weak-$*$ TV collapse witness and
  formal refutations of Lemma 12, Theorem 3, and Corollary 4 at `p ≡ 1/2`.
- [`NonemptyInterior.lean`](Papers/arxiv_2505_17851/NonemptyInterior.lean): Remark 5 exponential-family zero-probability
  boundaries and Remark 6 nonempty-interior / finite-`Θ` convex combinations of generalized Bayes rules.
- [`SimpleNull.lean`](Papers/arxiv_2505_17851/SimpleNull.lean): Theorem 5 and repaired Corollary 6 (`ℓ ≤ u` and atomless
  deterministic `ℓ < u`).
- [`SimpleNullModels.lean`](Papers/arxiv_2505_17851/SimpleNullModels.lean): Corollary 7, Geometric/Poisson/Gaussian/Beta/Binomial/i.i.d.
  instantiations, and Section IV-D NP & MLR UMP reductions.
- [`ProspectConcavity.lean`](Papers/arxiv_2505_17851/ProspectConcavity.lean): restricted strict concavity of `prospectWeight (69 / 100)`
  on `[0, 2/5]` and integral symmetrization lemma.
- [`SimpleNullNormalExample.lean`](Papers/arxiv_2505_17851/SimpleNullNormalExample.lean): Section IV-B Normal two-sided rule,
  CDF power formula, size-`0.1` NP bound `p ≤ 2/5`, and `β = 1` symmetry/uniqueness.
- [`SimpleNullExamples.lean`](Papers/arxiv_2505_17851/SimpleNullExamples.lean): Section IV-C Binomial two-sided rule,
  4-term size formula, size-`0.09` NP bound `p ≤ 2/5`, and `β = 1` symmetry (`877 / 1125`).
- [`CompositeIntegrated.lean`](Papers/arxiv_2505_17851/CompositeIntegrated.lean): Theorems 8–9 and Section V-A Normal
  integrated-null example.
- [`CompositeMinimax.lean`](Papers/arxiv_2505_17851/CompositeMinimax.lean): Theorem 10 and least-favorable distribution
  structure under supremum false-alarm control.
- [`CompositeSupremumEndpoint.lean`](Papers/arxiv_2505_17851/CompositeSupremumEndpoint.lean): worst-case endpoint attainment
  for exponential-family two-sided rules on `[a, b]`.
- [`CompositeSupremum.lean`](Papers/arxiv_2505_17851/CompositeSupremum.lean): Theorem 11 and Section VI-A Normal
  supremum-null example.
- [`StrictIntervalCounterexamples.lean`](Papers/arxiv_2505_17851/StrictIntervalCounterexamples.lean): atomic Gaussian
  `ℓ = u` counterexamples to strict `ℓ < u` in Corollary 6, Theorem 9, and Theorem 11, plus
  joint intended-domain non-vacuity (`normalProspect_joint_nonvacuity`).

## Verification

Every theorem builds with zero `sorry`s and only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

```bash
lake build \
  PaperLib.Analysis.LocallyConvex.BishopPhelps \
  PaperLib.Probability.Decision.WeakCompactness
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2505_17851
  --slug arxiv-2505.17851 --check-lean-axioms
```
