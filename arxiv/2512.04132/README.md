# Lean 4 Formalization of *A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132v4`, MFPS XLI / ENTICS Vol. 5, DOI `10.46298/entics.17042`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Four statement discrepancies in the compiled source are formally refuted with explicit counterexamples, repaired sharply, and proved across all downstream arguments; see [Formalization Notes](#formalization-notes). Illustrative empirical simulation plots (`BinomialsFig`, `DataFig`) and uncompiled `\ignore{...}` Python listings are outside the formal theorem scope, while the exact Expectation Maximisation algorithm (`ProgramFig`), KL objective, Jeffrey-update monotonicity, and certified exact fixed point for the Section 6 mixture (`MixtureEqn`) are formalized in Lean.

## Source & Attribution

- **Title**: *A Fresh Look at Bivariate Binomial Distributions*
- **Author(s)**: Bart Jacobs
- **Copyright**: Copyright © 2026 Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04132 (`arXiv:2512.04132v4`); DOI: https://doi.org/10.46298/entics.17042; Electronic Notes in Theoretical Informatics and Computer Science, Volume 5 - Proceedings of MFPS XLI (December 20, 2025) entics:17042
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations reside strictly in `namespace Papers.arxiv_2512_04132` across the modules in [`Papers/arxiv_2512_04132/`](Papers/arxiv_2512_04132/):

| Module | Sections / Labels Covered | Key Canonical Carriers |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_04132/Defs.lean) | §§1, 2.1–2.3, 4 (`FlipEqn`, `BinomialEqn`, `MltFunctorEqn`, `FlrnEqn`, `ValidityEqn`, `ProdConvSubsec`, `ConvolutionEqn`, `PushEqn`, `DaggerEqn`, `VarCovarEqn`) | `PMF`, `Multiset`, `unitInterval`, `ProbabilityTheory.binomial`, `bernoulliMeasure`, `Measure.convolutionPower`, `ProbabilityTheory.posterior`, `variance`, `covariance` |
| [`BivBinomialDefs.lean`](Papers/arxiv_2512_04132/BivBinomialDefs.lean) | §§2.4, 3, 4 (`MultinomialEqn`, `MarginalHeadsDef`, `NaryMarginalHeadsEqn`, `BivBinDef`, `BivBinEqn`, `MeanEqn`, `ProjDiag`) | `TauCeti.Probability.multinomialMeasure`, `Multiset.countPerms`, `Nat.multinomial` |
| [`Preliminaries.lean`](Papers/arxiv_2512_04132/Preliminaries.lean) | §2.4 (`BinomialLem`, `MultinomialLem`, Discrepancy 1) | `ProbabilityTheory.binomial`, `TauCeti.Probability.multinomialMeasure` |
| [`BivariateBinomial.lean`](Papers/arxiv_2512_04132/BivariateBinomial.lean) | §3 (`MarginalHeadsCoefficientLem`, `BivBinEx`, `FormulationRem`, `BivBinAltEqn`, `MarginalHeadsInverseEqn`, `BivBinMarginalLem`, `BivBinConvolutionProp`, Discrepancy 4) | `MvPolynomial`, `PMF`, `Multiset` |
| [`Moments.lean`](Papers/arxiv_2512_04132/Moments.lean) | §4 (`BivBinMeanLem`, `BivBinVarCovarThm`, `RecoverFact`, Discrepancy 2) | `PMF`, `variance`, `covariance` |
| [`LaplaceDirichlet.lean`](Papers/arxiv_2512_04132/LaplaceDirichlet.lean) | §5 (`BetaLem`, sunrise rule, `DirichletLem`, `BivBinDirichletProp`, Discrepancy 3) | `betaMeasure`, `TauCeti.Probability.dirichletMeasure`, `dirichletMultinomialMeasure`, `countableBayesPosteriorKernel`, `betaBinomialPosteriorKernel` |
| [`LaplacePoisson.lean`](Papers/arxiv_2512_04132/LaplacePoisson.lean) | §5 (`PoissonLaplaceEqn`, `BivBinPoissonProp`) | `ProbabilityTheory.poissonMeasure` |
| [`ExpectationMaximization.lean`](Papers/arxiv_2512_04132/ExpectationMaximization.lean) | §6 (`MixtureEqn`, `ProgramFig`, KL objective) | `InformationTheory.discreteKLDiv`, `InformationTheory.klDiv` |

## Source-to-Lean Correspondence

| Paper Reference (`bivariate-binomial.tex`) | Lean Declaration(s) (`Papers.arxiv_2512_04132.*`) | Notes |
| :--- | :--- | :--- |
| Eq. (1)–(2) (`FlipEqn`, `BinomialEqn`) | `flipPMF`, `coinBias`, `flipEquiv`, `flipNatPMF`, `binomialPMF`, `binomialNatPMF`, `toMeasure_flipNatPMF`, `toMeasure_binomialNatPMF` | Bridged to `bernoulliMeasure` and `binomial` |
| Eq. (3)–(5), (17) (`MltFunctorEqn`, `FlrnEqn`, `ValidityEqn`, `VarCovarEqn`) | `count_map_eq_sum_filter`, `flrn`, `validity`, `pmfVar`, `pmfCov`, `validity_eq_integral`, `pmfVar_eq_variance`, `pmfCov_eq_covariance` | Bridged to Bochner integrals, `variance`, and `covariance` |
| §2.2, Eq. (6) (`ProdConvSubsec`, `ConvolutionEqn`) | `pmfProd`, `IsNonEntwined`, `isNonEntwined_fin2_iff`, `pmfConv`, `pmfConvPow`, `toMeasure_pmfConv`, `toMeasure_pmfConvPow` | Non-entanglement determinant criterion and `convolutionPower` bridge |
| §2.3, Eq. (7)–(8) (`PushEqn`, `DaggerEqn`) | `pmfDaggerAt`, `pmfDagger`, `toMeasure_pmfDaggerAt_eq_posterior` | Bridged to Mathlib posterior kernel `((Kernel.ofPMF c)†ω.toMeasure)` |
| Lemma 2.1 (`BinomialLemConv`, `BinomialLemMeanVar`) | `binomialNatPMF_eq_pmfConvPow`, `pmfConv_binomialNatPMF`, `validity_binomialPMF`, `pmfVar_binomialPMF`, `pmfVar_binomialNatPMF` | Discrepancy 1: variance repaired to `K * r * (1 - r)` ([Formalization Notes](#formalization-notes)) |
| Eq. (9) (`MultinomialEqn`) & Lemma 2.2 (`MultinomialLem`) | `multisetCoeff`, `multinomialFinSuppPMF`, `multinomialPMF`, `multinomialSubPMF`, `binCountEquiv`, `map_binCountEquiv_binomialPMF`, `pmfConv_multinomialFinSuppPMF`, `pmfConv_multinomialPMF`, `tsum_multinomialFinSuppPMF_mul_count*`, `sum_multinomialPMF_mul_count*` | General finite-support carrier `X` (`multinomialFinSuppPMF`) and `[Fintype X]` bridge to `TauCeti.Probability.multinomialMeasure` |
| Def. 3.1 & Eq. (10) (`MarginalHeadsDef`, `NaryMarginalHeadsEqn`) | `marginalHeads`, `marginalHeadsFin`, `marginalHeadsN`, `marginalHeadsNFin` | Bivariate and `N`-ary marginal heads homomorphisms |
| Lemma 3.2 (`MarginalHeadsCoefficientLem`) & Eq. (11) (`VandermondeBinaryEqn`) | `sum_multisetCoeff_marginalHeadsN_eq_prod_choose`, `sum_multisetCoeff_marginalHeads_eq_choose_mul_choose` | Proved for arbitrary `N : ℕ` via `MvPolynomial` coefficient extraction (generalizing Eq. (11)) |
| Def. 3.3 & Eq. (12) (`BivBinDef`, `BivBinEqn`) | `bivBinomialPMF`, `bivBinomialNatPMF`, `bivBinomialPMF_apply`, `multivarBinomialPMF` | Pushforward of multinomial along marginal heads |
| Example 3.4 (`BivBinEx`) | `exTwoCoin`, `not_isNonEntwined_exTwoCoin`, `multinomialPMF_two_exTwoCoin_values`, `bivBinomialPMF_two_exTwoCoin_values` | Exact `K = 2` probabilities and entanglement check |
| Remark 3.5(1)–(2), Eq. (13)–(14) (`FormulationRem`, `BivBinAltEqn`, `MarginalHeadsInverseEqn`) | `bivBinAltLiteralWeight`, `bayramogluElmastasWeight`, `map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF`, `toReal_map_marginalTailsFin_multinomialSubPMF`, `filter_marginalHeads_eq_image_of_le`, `bivBinomialPMF_apply_of_le`, `bivBinomialPMF_apply_of_lt` | Discrepancy 4: literal repeated-`γ(0,0)` sum refuted; Bayramoğlu–Elmastaş marginal-tails formula proved ([Formalization Notes](#formalization-notes)) |
| Lemma 3.6 (`BivBinMarginalLem`), Eq. (15) (`ProjDiag`) & Prop. 3.7 (`BivBinConvolutionProp`) | `projTwoCoin`, `projFin`, `map_fst_bivBinomialPMF`, `map_snd_bivBinomialPMF`, `bivBinomialPMF_pmfProd`, `IsNonEntwined.bivBinomialPMF`, `pmfConv_bivBinomialNatPMF`, `bivBinomialNatPMF_eq_pmfConvPow` | Marginal binomials, non-entwined factorization, convolution closure |
| Eq. (16) (`MeanEqn`), Lemma 4.1 (`BivBinMeanLem`) & Thm. 4.2 (`BivBinVarCovarThm`) | `meanPairTwoCoin`, `meanPairBivBin`, `meanPairTwoCoin_eq_marginals`, `validity_bivBinomialPMF_projFin`, `meanPairBivBin_eq`, `pmfVar_bivBinomialPMF`, `pmfCov_bivBinomialPMF` | `K`-scaling laws for mean, variance, and covariance |
| Fact 4.3 (`RecoverFact`) | `recoverTwoCoinWeights`, `recoverTwoCoin`, `recoverTwoCoin_bivBinomialPMF`, `bivBinomialPMF_injective`, `not_injective_bivBinomialPMF_zero`, `recoverFact_nonvacuous`, `not_forall_recoverFact_literal` | Discrepancy 2: sign, missing `1/K` factor, and `1 ≤ K` repaired ([Formalization Notes](#formalization-notes)) |
| Lemma 5.1 (`BetaLem`) & Sunrise rule | `betaMeasure_mean`, `betaBinomial_conjugate_posterior`, `posterior_betaMeasure_clampedBinomialKernel`, `betaBinomial_laplace_rule`, `laplace_sunrise_rule` | Beta–binomial conjugation and `(K + 1) / (K + 2)` rule |
| Lemma 5.2 (`DirichletLem`) | `dirichletMeasure_mean`, `countableBayesPosteriorKernel_dirichlet_multinomial_multiset`, `posterior_dirichletMeasure_multinomialCountKernel_multiset`, `dirichlet_laplace_rule` | Dirichlet–multinomial conjugation and `flrn(ψ + φ)` |
| Prop. 5.3 (`BivBinDirichletProp`) | `bivBinDirichlet_posterior_eq_mixture`, `bivBinDirichlet_posterior_dagger_eq_mixture`, `bivBinDirichletProp_posterior_mean`, `bivBinDirichletProp_posterior_mean_eq_flrn_avg`, `bivBinDirichletProp_posterior_mean_dagger`, `bivBinDirichletProp_unweighted_counterexample`, `not_forall_bivBinDirichletProp_literal` | Discrepancy 3: unweighted sum refuted (`8/21 ≠ 5/14`); Dirichlet–multinomial weighted fiber average proved ([Formalization Notes](#formalization-notes)) |
| Eq. (18) (`PoissonLaplaceEqn`) & Prop. 5.4 (`BivBinPoissonProp`) | `bind_poissonPMF_binomialNatPMF`, `pmfDaggerAt_binomial_poisson`, `validity_pmfDaggerAt_binomial_poisson`, `bind_poissonPMF_binomialNatPMF_ne_zero`, `pppTerm`, `hasSum_poisson_mul_bivBinomial`, `validity_pmfDaggerAt_bivBinomialNatPMF_poisson`, `bind_poissonPMF_bivBinomialNatPMF_ne_zero_of_full_support`, `exists_bivBinomialNatPMF_poisson_nonvacuity` | Poisson-prior Bayesian inversion and posterior means |
| §6, Eq. (19) (`MixtureEqn`), Fig. 3 (`ProgramFig`) | `pmfKL`, `klDiv_toMeasure_eq_ofReal_pmfKL`, `jeffreyUpdate`, `doubleDagger`, `pmfKL_bind_le_of_doubleDagger_kl`, `pmfKL_bind_jeffreyUpdate_le`, `bivBinomialEMChan`, `bivBinomialEMStep`, `recoverTwoCoinWeights_neg_witness`, `bivBinomialEMStep_fixedPoint`, `emTrueMixture`, `emTrueMixture_fixedPoint` | KL surrogate bound, Jeffrey descent, nonnegativity guard off the bivariate binomial locus, exact `K = 15` EM fixed point |

## Verification

Verified on Lean `v4.36.0` (`propext`, `Classical.choice`, `Quot.sound` only):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_04132'
lake exe axioms --module 'Papers.arxiv_2512_04132'
```

## Formalization Notes

Source: Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions*, `arXiv:2512.04132v4` (DOI: `10.46298/entics.17042`; compiled LaTeX source `bivariate-binomial.tex`).

All four discrepancies below are local, repairable statement issues encountered while formalizing the compiled source. For each item, the Lean 4 formalization supplies a concrete counterexample and universal refutation of the literal printed statement together with the sharp repaired statement and proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition, the Lean formalization makes explicit several standard domain hypotheses that are implicit in the source text: `multinomialFinSuppPMF` (`Papers/arxiv_2512_04132/BivBinomialDefs.lean`) and its convolution and moment laws (`pmfConv_multinomialFinSuppPMF`, `tsum_multinomialFinSuppPMF_mul_count*` in `Papers/arxiv_2512_04132/Preliminaries.lean`) accept an arbitrary carrier `X` with finite support `hω : ω.support.Finite` (matching Eq. (9) and Lemma 2.2(2)–(3), and proved equal to the `[Fintype X]` specialization `multinomialPMF` by `multinomialFinSuppPMF_eq_multinomialPMF`, while `multinomialSubPMF` and `bivBinomialPMF` operate on finite carriers); Fact 4.3 (`Papers/arxiv_2512_04132/Moments.lean`) explicitly requires `1 ≤ K` (proved necessary by `not_injective_bivBinomialPMF_zero`); Dirichlet prior statements (`Papers/arxiv_2512_04132/LaplaceDirichlet.lean`) take `[Nonempty X]` and full-support parameters; Bayesian inversion (`pmfDaggerAt`, `pmfDagger`) explicitly requires nonzero pushforward mass; and `bivBinomialEMStep` (`Papers/arxiv_2512_04132/ExpectationMaximization.lean`) records weight nonnegativity in `recoverTwoCoin` off the bivariate binomial locus.

---

### Discrepancy 1 — Variance of the binomial distribution (Lemma 2.1(2))

- **Source location**: `bivariate-binomial.tex:1106-1108`, Lemma 2.1(2) (`arXiv:2512.04132v4`).
- **Printed statement**:
  $$\operatorname{var}\big(\operatorname{binomial}[K]\,(r)\big) = K \cdot (K - 1) \cdot r.$$
- **Discrepancy**: For $K = 1$ and $r = \frac{1}{2}$, the printed expression evaluates to $1 \cdot 0 \cdot \frac{1}{2} = 0$, whereas $\operatorname{var}(\operatorname{flip}(\frac{1}{2})) = \frac{1}{4}$. For $K = 2$ and $r = \frac{1}{2}$, the printed expression gives $1$ instead of $\frac{1}{2}$. The factor $(K - 1)$ appears to be a slip for $(1 - r)$.
- **Sharp repair**:
  $$\operatorname{var}\big(\operatorname{binomial}[K]\,(r)\big) = K \cdot r \cdot (1 - r).$$
- **Lean declarations** (`Papers/arxiv_2512_04132/Preliminaries.lean`):
  - Counterexamples: `Papers.arxiv_2512_04132.binomialLem_var_counterexample_one`, `Papers.arxiv_2512_04132.binomialLem_var_counterexample_two`, `Papers.arxiv_2512_04132.binomialNatLem_var_counterexample_one`, `Papers.arxiv_2512_04132.binomialNatLem_var_counterexample_two`.
  - Universal refutations: `Papers.arxiv_2512_04132.not_forall_pmfVar_binomial_eq_erratum`, `Papers.arxiv_2512_04132.not_forall_ge_two_pmfVar_binomial_eq_erratum`, `Papers.arxiv_2512_04132.not_forall_pmfVar_binomialNat_eq_erratum`.
  - Repaired theorems: `Papers.arxiv_2512_04132.pmfVar_binomialPMF`, `Papers.arxiv_2512_04132.pmfVar_binomialNatPMF`.

---

### Discrepancy 2 — Two-coin parameter recovery from mean and covariance (Fact 4.3)

- **Source location**: `bivariate-binomial.tex:1912-1914`, Fact 4.3 (`arXiv:2512.04132v4`).
- **Printed statement**:
  $$\gamma(1,1) = \frac{1}{K} \cdot \Big(\operatorname{cov}(\sigma, \Pi_1, \Pi_2) - (\sigma \models \Pi_1) \cdot (\sigma \models \Pi_2)\Big).$$
- **Discrepancy**: From Theorem 4.2 and Lemma 4.1,
  $$\operatorname{cov}(\sigma, \Pi_1, \Pi_2) = K \cdot \big(\gamma(1,1) - \gamma_1(1)\gamma_2(1)\big), \qquad (\sigma \models \Pi_i) = K \cdot \gamma_i(1),$$
  so solving for $\gamma(1,1)$ requires dividing $(\sigma \models \Pi_1)(\sigma \models \Pi_2)$ by $K^2$ (giving an inner $\frac{1}{K}$ factor) and **adding** rather than **subtracting** that term. In addition, the recovery and injectivity conclusion implicitly requires $1 \le K$ (for $K = 0$, every two-coin distribution $\gamma$ yields the Dirac point mass $1|0,0\rangle$). At $K = 2$ on the paper's Example 3.4 coin $\gamma = \frac{3}{8}|0,0\rangle + \frac{5}{12}|0,1\rangle + \frac{1}{12}|1,0\rangle + \frac{1}{8}|1,1\rangle$, the literal formula evaluates to $-\frac{41}{192} \neq \frac{1}{8}$ (and at $K = 1$ to $-\frac{29}{288} \neq \frac{1}{8}$).
- **Sharp repair**: Assuming $1 \le K$ and $\sigma = \operatorname{bvbn}[K]\,(\gamma)$,
  $$\gamma(1,1) = \frac{1}{K} \cdot \left(\operatorname{cov}(\sigma, \Pi_1, \Pi_2) + \frac{1}{K} \cdot (\sigma \models \Pi_1) \cdot (\sigma \models \Pi_2)\right).$$
  Note also that in the EM iteration (Figure 3), the double dagger may lie outside the bivariate binomial locus, so recovering a valid probability distribution on $\{0,1\}^2$ requires nonnegativity of the recovered weights (witnessed at $K = 2$ on $\sigma = \frac{1}{2}|0,0\rangle + \frac{1}{2}|2,2\rangle$, where the repaired $(1,0)$ weight is $-\frac{1}{4}$).
- **Lean declarations** (`Papers/arxiv_2512_04132/Moments.lean`, `Papers/arxiv_2512_04132/ExpectationMaximization.lean`):
  - Counterexamples & non-vacuity: `Papers.arxiv_2512_04132.recoverFact_literal_counterexample`, `Papers.arxiv_2512_04132.recoverFact_nonvacuous`, `Papers.arxiv_2512_04132.not_injective_bivBinomialPMF_zero`, `Papers.arxiv_2512_04132.recoverTwoCoinWeights_neg_witness`.
  - Universal refutations: `Papers.arxiv_2512_04132.not_forall_recoverFact_literal`, `Papers.arxiv_2512_04132.not_forall_ge_two_recoverFact_literal`.
  - Repaired definitions & theorems: `Papers.arxiv_2512_04132.recoverTwoCoinWeights`, `Papers.arxiv_2512_04132.recoverTwoCoinWeights_bivBinomialPMF`, `Papers.arxiv_2512_04132.recoverTwoCoin`, `Papers.arxiv_2512_04132.recoverTwoCoin_bivBinomialPMF`, `Papers.arxiv_2512_04132.bivBinomialPMF_injective`.

---

### Discrepancy 3 — Posterior mean in bivariate binomial Dirichlet updating (Proposition 5.3)

- **Source location**: `bivariate-binomial.tex:2056-2059` (and proof lines 2086–2099), Proposition 5.3 (`arXiv:2512.04132v4`).
- **Printed statement**:
  $$\operatorname{mean}\!\Big(\operatorname{bvbn}[K]^{\dag}_{\operatorname{Dir}(\psi)}(n_1, n_2)\Big) = \operatorname{flrn}\!\left(\sum_{\varphi \in \mathcal{M}[K]\,(\mathbf{2} \times \mathbf{2}),\, \operatorname{mh}(\varphi) = (n_1, n_2)} \psi + \varphi\right).$$
- **Discrepancy**: In the paper's proof sketch, step 2086 replaces each fiber component's integral $\int \operatorname{mn}[K]\,(\gamma)(\varphi)\,\operatorname{Dir}(\psi)(\gamma)\,\gamma\,\mathrm{d}\gamma = P(\varphi \mid \psi)\,\operatorname{flrn}(\psi + \varphi)$ by an unweighted mean, dropping the prior-predictive Dirichlet–multinomial fiber weights $P(\varphi \mid \psi) = (\operatorname{mn}[K]_*\operatorname{Dir}(\psi))(\varphi)$. Because $P(\varphi \mid \psi)$ varies across multisets $\varphi$ in the same marginal-heads fiber (and in particular does not cancel inside $\operatorname{flrn}$), the unweighted multiset sum disagrees with the posterior expectation. For $K = 2$, $(n_1, n_2) = (1, 1)$, and $\psi = |0,0\rangle + |0,1\rangle + |1,0\rangle + 2|1,1\rangle$ (which has full support), the fiber is $\{|0,0\rangle + |1,1\rangle, |0,1\rangle + |1,0\rangle\}$ with Dirichlet–multinomial weights $\frac{2}{15}$ and $\frac{1}{15}$; the true posterior expectation at $(1, 1)$ is $\frac{2 \cdot 3 + 1 \cdot 2}{3 \cdot 7} = \frac{8}{21}$, whereas the unweighted formula gives $\frac{3 + 2}{7 + 7} = \frac{5}{14} \neq \frac{8}{21}$.
- **Sharp repair**: Weight each term $\operatorname{flrn}(\psi + \varphi)$ (equivalently each multiset $\psi + \varphi$, since $\|\psi + \varphi\| = \|\psi\| + K$ is constant across the fiber) by the normalized Dirichlet–multinomial fiber probability $w(\varphi) = P(\varphi \mid \psi) / \sum_{\varphi'} P(\varphi' \mid \psi)$:
  $$\operatorname{mean}\!\Big(\operatorname{bvbn}[K]^{\dag}_{\operatorname{Dir}(\psi)}(n_1, n_2)\Big) = \sum_{\varphi \in \mathcal{F}(K, n_1, n_2)} w(\varphi) \cdot \operatorname{flrn}(\psi + \varphi).$$
- **Lean declarations** (`Papers/arxiv_2512_04132/LaplaceDirichlet.lean`):
  - Counterexample & universal refutation: `Papers.arxiv_2512_04132.bivBinDirichletProp_unweighted_counterexample`, `Papers.arxiv_2512_04132.not_forall_bivBinDirichletProp_literal`.
  - Repaired theorems: `Papers.arxiv_2512_04132.bivBinDirichlet_posterior_eq_mixture`, `Papers.arxiv_2512_04132.bivBinDirichlet_posterior_dagger_eq_mixture`, `Papers.arxiv_2512_04132.bivBinDirichletProp_posterior_mean`, `Papers.arxiv_2512_04132.bivBinDirichletProp_posterior_mean_eq_flrn_avg`, `Papers.arxiv_2512_04132.bivBinDirichletProp_posterior_mean_dagger`.

---

### Discrepancy 4 — Repeated $\gamma(0,0)$ factor in the quoted Bayramoğlu–Elmastaş formula (Equation (13))

- **Source location**: `bivariate-binomial.tex:1403-1412`, Remark 3.5(1), Equation (13) (`arXiv:2512.04132v4`).
- **Printed statement**:
  $$\sum_{0 \le k, l \le K} \sum_{\max(0, k+l-K) \le i \le \min(k, l)} \frac{K!}{i! (k-i)! (l-i)! (K-k-l+i)!} \cdot \gamma(0,0)^i \cdot \gamma(0,0)^{k-i} \cdot \gamma(0,0)^{l-i} \cdot \gamma(0,0)^{K-k-l+i}\,|k, l\rangle.$$
- **Discrepancy**: Typographical repetition of $\gamma(0,0)$ in all four probability factors. With $\gamma(0,0)$ repeated four times, the coefficients do not sum to $1$ (e.g., at $K = 1$ with the Example 3.4 distribution $\gamma$, each of the four points $(k, l)$ gets weight $\frac{3}{8}$ for total weight $\frac{3}{2} \neq 1$) and fail to equal the marginal-tails probabilities (e.g., $\frac{3}{8} \neq \frac{1}{12}$ at $(0, 1)$, and $\frac{3}{8} \neq \frac{5}{12}$ at $(1, 0)$).
- **Sharp repair**: Replace the four factors by $\gamma(0,0)^i \cdot \gamma(0,1)^{k-i} \cdot \gamma(1,0)^{l-i} \cdot \gamma(1,1)^{K-k-l+i}$, which equals the pushforward of $\operatorname{mn}[K]\,(\gamma)$ along the marginal-tails map $\varphi \mapsto (\varphi(0,0)+\varphi(0,1),\, \varphi(0,0)+\varphi(1,0))$ (equivalently $\operatorname{bvbn}[K]\,(\operatorname{flip}(\gamma))$).
- **Lean declarations** (`Papers/arxiv_2512_04132/BivariateBinomial.lean`):
  - Literal definition & counterexamples: `Papers.arxiv_2512_04132.bivBinAltLiteralWeight`, `Papers.arxiv_2512_04132.bivBinAltLiteralWeight_one_exTwoCoin_sum_ne_one`, `Papers.arxiv_2512_04132.not_forall_bivBinAltLiteralWeight_sum_eq_one`, `Papers.arxiv_2512_04132.bivBinAltLiteralWeight_one_exTwoCoin_ne_marginalTails`, `Papers.arxiv_2512_04132.not_forall_bivBinAltLiteralWeight_eq_marginalTails`.
  - Repaired formula & marginal-tails equivalence: `Papers.arxiv_2512_04132.bayramogluElmastasWeight`, `Papers.arxiv_2512_04132.map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF`, `Papers.arxiv_2512_04132.toReal_map_marginalTailsFin_multinomialSubPMF`, `Papers.arxiv_2512_04132.toReal_map_marginalTails_multinomialPMF`.
