# Robust Competitive Ratio for Deterministic Monopoly Pricing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robust Competitive Ratio for Deterministic Monopoly Pricing* by Tim S. G. van Eck, Pieter Kleer, and Johan S. H. van Leeuwaarden (`arXiv:2509.06619`).

## Formalization Notes

The items below record statement discrepancies identified in the compiled preprint `Main.tex` (`arXiv:2509.06619`, submitted 2025-09-08). Each item is accompanied by a compiling Lean counterexample in `Papers/arxiv_2509_06619/Errata.lean` on valuation distributions satisfying all standing assumptions of the paper, together with the amended theorem proved under standard Lean axioms.

### 1. Missing Square in the Closed-Form Low Price `p_l^*` (`th:optimal_price_variance`, `Main.tex:643`)

- **Source statement (`arXiv:2509.06619`, `Main.tex:643`)**: The closed-form formula for the optimal low price in the mean-variance-support setting is printed as
  $$p_l^* = \mu - \sigma \cdot \left(\left(\frac{\mu}{2\sigma} + \sqrt{\frac{8}{27} + \frac{\mu}{2\sigma}}\right)^{\frac{1}{3}} + \left(\frac{\mu}{2\sigma} - \sqrt{\frac{8}{27} + \frac{\mu}{2\sigma}}\right)^{\frac{1}{3}}\right),$$
  omitting the square on $(\mu / (2\sigma))^2$ inside both square roots.
- **Mathematical explanation**: Equating the two low-regime ratio branches $(\mu - p)^2 / ((\mu - p)^2 + \sigma^2) = p(\mu - p) / (\mu(\mu - p) + \sigma^2)$ with $t = (\mu - p) / \sigma > 0$ yields the depressed cubic $t^3 + 2t = \mu / \sigma$. By Cardano's formula, the discriminant inside the square root is $(2/3)^3 + (\mu / (2\sigma))^2 = 8/27 + (\mu / (2\sigma))^2$. The numerical values in Table 1 (`Main.tex:674-684`) match the squared discriminant rather than the printed expression.
- **Counterexample (`Errata.lean`: `erratum_cardano_missing_square`)**: At $\mu = 3$, $\sigma = 1$, $\beta = 6$ (satisfying $0 < \mu < \beta$, $0 < \sigma^2 < \mu(\beta - \mu)$, and $\sigma < \sigma^*$), the cubic $t^3 + 2t = 3$ has unique root $t = 1$, giving the unique optimal robust price $p_l^* = 2$ with worst-case competitive ratio $1/2$. The printed formula evaluates to a strictly smaller positive price (`varLowPriceLiteral 3 1 < 2`) whose worst-case competitive ratio on `varianceAmbiguitySet 3 1 6` is strictly less than $1/2$.
- **Amended statement (`VarianceOpt.lean`, `VariancePricing.lean`)**: `varLowPrice` uses the exact real cube-root Cardano discriminant $\sqrt{8/27 + (\mu / (2\sigma))^2}$, and `optimal_price_variance` proves global optimality on `varianceAmbiguitySet μ σ β`.

### 2. Non-Uniqueness of the Implicit Threshold Equation `R(p_l^*, σ^*) = R(p_h^*, σ^*)` (`th:optimal_price_variance`, `Main.tex:646-647`; Appendix F, `Main.tex:1045-1047`)

- **Source statement (`arXiv:2509.06619`, `Main.tex:646-647` and `Main.tex:1045-1047`)**: The variance switching threshold $\sigma^*$ is specified implicitly as the solution to $R(p_l^*, \sigma^*) = R(p_h^*, \sigma^*)$, and the second lemma in Appendix F states that $p_l^*$ is optimal for $\sigma \leq \sigma^*$ and $p_h^*$ is optimal for $\sigma \geq \sigma^*$.
- **Mathematical explanation**: Because $p_l^*(\sigma)$ decreases in $\sigma$ while $p_h^*(\sigma)$ increases in $\sigma$, whenever $\beta > (3/2)\mu$ there is a smaller dispersion level $\sigma_0 \in (0, \sigma^*)$ at which the two candidate prices coincide inside the low regime: $p_l^*(\sigma_0) = p_h^*(\sigma_0) < \tau_1(\sigma_0)$. Consequently $R(p_l^*(\sigma_0), \sigma_0) = R(p_h^*(\sigma_0), \sigma_0)$ holds trivially at $\sigma_0$, even though $p_l^*$ remains strictly optimal for $\sigma \in (\sigma_0, \sigma^*)$.
- **Counterexample (`Errata.lean`: `erratum_threshold_nonunique`)**: At $\mu = 1$, $\beta = 2$, and $\sigma_0 = \sqrt{\sqrt{5} - 2} \in (0, 1)$, both `varLowPrice 1 σ₀` and `varHighPrice 1 σ₀ 2` equal $(\sqrt{5} - 1)/2 < 3 - \sqrt{5} = \tau_1(\sigma_0)$, so `infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varLowPrice 1 σ₀) = infCompRatio (varianceAmbiguitySet 1 σ₀ 2) (varHighPrice 1 σ₀ 2)`. However, $\sigma_0 < 3/5 < \sigma^*$ (`varThreshold 1 2`), and at $\sigma = 3/5$ the high price `varHighPrice 1 (3/5) 2` yields a strictly lower worst-case competitive ratio than `varLowPrice 1 (3/5)`.
- **Amended statement (`VarianceOpt.lean`, `VariancePricing.lean`)**: `varThreshold μ β` is defined as the unique $\sigma^* \in (0, \sqrt{\mu(\beta - \mu)})$ equating the two regime optima `varRegime1Max μ σ^* = varRegime2Max μ σ^* β` — equivalently (`optimal_price_variance_threshold_iff`), the unique solution to $R(p_l^*, \sigma^*) = R(p_h^*, \sigma^*)$ satisfying $p_l^*(\sigma^*) \leq \tau_1(\sigma^*) \leq p_h^*(\sigma^*)$. With this characterization, both parts of `optimal_price_variance` and the Appendix F threshold lemma hold unconditionally.

### 3. Variable Typo and Possibly Empty Intersection Set for `\bar{p}_h` (`th:optimal_price_q` item `(iii)`, `Main.tex:774`)

- **Source statement (`arXiv:2509.06619`, `Main.tex:774`)**: Item `(iii)` of Theorem `th:optimal_price_q` defines $\bar{p}_h$ as the right-most solution in $(0, \tau_2]$ to
  $$\frac{\beta^q - \bar{p}_l^q + \beta \bar{p}_l^{q-1}}{2\beta - \bar{p}_l} = \frac{s}{\mu}.$$
- **Mathematical explanation**: First, the equation contains a typographical variable reference $\bar{p}_l$ in place of $\bar{p}_h$ (equating $g_{2a}(p) = g_{2b}(p)$ for $p > 0$ gives $(\beta^q - p^q + \beta p^{q-1}) / (2\beta - p) = s / \mu$). Second, the left-hand side $H(p) = (\beta^q - p^q + \beta p^{q-1}) / (2\beta - p)$ is strictly increasing on $[0, \beta]$ with $H(0) = \beta^{q-1} / 2$. Whenever $s / \mu \leq \beta^{q-1} / 2$ (equivalently $\beta \geq 2^{1/(q-1)} \tau_2$), $H(p) > s / \mu$ on all of $(0, \tau_2]$, so the equation has no solution in $(0, \tau_2]$; in this regime $g_{2a}(p) < g_{2b}(p)$ throughout $(0, \tau_2]$ and the high-regime candidate reduces to $\hat{p}_h$.
- **Counterexample (`Errata.lean`: `erratum_frac_high_intersection_empty`)**: At $q = 2$, $\mu = 1$, $\beta = 3$, $s = 5/4$ (satisfying $1 < q$, $0 < \mu < \beta$, $\mu^q < s < \mu \beta^{q-1}$, with nonempty `ambiguitySet 1 (5/4) 3 (fun x ↦ x ^ 2)` and $\tau_2 = 5/4$), every $p \in (0, 5/4]$ satisfies $(3^2 - p^2 + 3p) / (6 - p) > 3/2 > 5/4$, so no solution exists in $(0, \tau_2]$.
- **Amended statement (`FracOpt.lean`, `FractionalMoments.lean`)**: `fracBarHigh μ s β q` is defined as the unique solution in $(0, \tau_2)$ to `fracHighRatio β q p = s / μ` when $\beta^{q-1} / 2 < s / \mu$, and `0` when $s / \mu \leq \beta^{q-1} / 2$ (so `max (fracBarHigh μ s β q) (fracHatHigh μ s q) = fracHatHigh μ s q` in the empty-intersection regime). `optimal_price_frac` proves exact global optimality and candidate membership across both regimes.

## Source & Attribution

- **Title**: *Robust Competitive Ratio for Deterministic Monopoly Pricing*
- **Author(s)**: Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden
- **Copyright**: Copyright © 2025 Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06619 (`arXiv:2509.06619v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Carriers**: Valuation distributions are formalized as Borel probability measures `MeasureTheory.Measure ℝ` supported on `[0, β]` (`IsProbabilityMeasure P`, `P (Set.Icc 0 β)ᶜ = 0`), with general dispersion functionals modeled by strictly convex differentiable functions `φ : ℝ → ℝ` (`StrictConvexOn ℝ (Set.Icc 0 β) φ`, `DifferentiableOn ℝ φ (Set.Icc 0 β)`).
- **Coverage**: All 15 formal mathematical statements in `Main.tex` (`arXiv:2509.06619`, submitted 2025-09-08) — 5 theorems, 3 propositions, and 7 lemmas — together with the Section 3.1 mean-range benchmark, the Section 3.2 unit-cost shift invariance, and self-contained proofs of cited prerequisite results (including Lemma `lem:rev_price` and Proposition `prop:sup_ce`) are formalized. Three statement discrepancies in the compiled preprint (`th:optimal_price_variance` and `th:optimal_price_q`) are amended in the main theorems and documented with compiling counterexamples in `Errata.lean` and `## Formalization Notes`.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2509_06619` and are exported via `Papers/arxiv_2509_06619.lean`.

## Section-to-Module Map

| Source section / item (`Main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`sec:model`), Section 3.2 unit cost (`CR_c`, `eq:ambiguityk2`) | `Model.lean` | `rev`, `optRev`, `compRatio`, `condExpTail`, `meanRangeSet`, `ambiguitySet`, `shiftedAmbiguitySet`, `twoPointMeasure`, `threePointMeasure`, `optRev_pos`, `inf_unitCostCompRatio_eq_shifted` |
| Section 3.1 mean-range benchmark (`WCTP`, `BCCE`, `CRKM`) | `MeanRange.lean` | `infTail_meanRange`, `supTail_meanRange`, `supCondExp_meanRange`, `infCompRatio_meanRange`, `infCompRatio_meanRange_eq_decomposition` |
| Section 4.1 (`sec23points`), Lemma `lemma:non-empty`, Lemma `lem:nn3pd`, Appendices A–B | `TwoThreePoint.lean` | `tauOne`, `tauTwo`, `alphaParam`, `ambiguitySet_nonempty_iff`, `twoPointDist_mem_low`, `twoPointDist_mem_high`, `threePointWeights_nonneg`, `threePointDist_mem_ambiguitySet` |
| Section 4.2 (`sec23pointsfund`), Propositions `prop:sup_tp`, `prop:inf_tp`, `prop:sup_ce`, Appendices C–D | `KeyQuantities.lean` | `supTail_ambiguitySet`, `continuousOn_supTail`, `infTail_ambiguitySet`, `continuousOn_infTail`, `supCondExp_ambiguitySet`, `continuousOn_supCondExp` |
| Section 3.1 Theorem `CRDT`, Section 3.2 Theorem `thm22`, Sections 4.3–4.4, Lemma `lemma:g(t)`, Appendix E | `Decomposition.lean` | `monotoneOn_bestCaseRev`, `compRatio_decomposition`, `infCompRatio_formula`, `worstCase_distribution_same` |
| Section 5.1 (`sec:var`), Theorem `th:optimal_price_variance`, Appendix F (`lemma:price1` and threshold lemma) | `VarianceOpt.lean`, `VariancePricing.lean` | `cardano_depressed_cubic_unique`, `varLowPrice`, `varHighPrice`, `varThreshold`, `infCompRatio_varianceAmbiguitySet`, `variance_optPrice_mem_pair`, `optimal_price_variance` |
| Section 5.1 Lemma `lem:rev_price`, Theorem `th:2prices` | `RevenueComparison.lean` | `revLowPrice`, `revHighPrice`, `revThreshold`, `infRev_varianceAmbiguitySet`, `optimal_rev_price_variance`, `revLowPrice_lt_varLowPrice`, `varHighPrice_lt_revHighPrice`, `optimal_prices_ordering` |
| Section 5.2 (`sec:frac`), Lemma `lemma:ulm`, Theorem `th:optimal_price_q`, Appendix G | `FracOpt.lean`, `FractionalMoments.lean` | `fracAlpha`, `fracG1b_unique_local_max`, `fracG2a_unique_local_max`, `infCompRatio_fracAmbiguitySet`, `optimal_price_frac_exists`, `optimal_price_frac_mem`, `optimal_price_frac` |
| Compiled-source statement discrepancies | `Errata.lean`, `## Formalization Notes` | `erratum_cardano_missing_square`, `erratum_threshold_nonunique`, `erratum_frac_high_intersection_empty` |
