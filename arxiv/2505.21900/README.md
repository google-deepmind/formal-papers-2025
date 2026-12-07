# Asymptotic Robustness in Biochemical Systems (`arXiv:2505.21900`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Asymptotic Robustness in Biochemical Systems* by Hyukpyo Hong, Diego
Rojas La Luz, and Gheorghe Craciun (`arXiv:2505.21900`, source files `main_arXiv_251031.tex` and
`shared_arXiv_251031.tex` dated `2025-11-01`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Asymptotic Robustness in Biochemical Systems*
- **Author(s)**: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe Craciun
- **Copyright**: Copyright © 2025 Hyukpyo Hong, Diego Rojas La Luz, Gheorghe Craciun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21900 (`arXiv:2505.21900v3`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included**: Every mathematical definition, lemma, theorem, remark, analytical example, and
  steady-state dose-response table from `main_arXiv_251031.tex` (Sections 3–6 and Appendix A.1–A.2),
  together with the unmodified and fully reversible phosphorylation--dephosphorylation futile
  cycle networks referenced in Sections 4.2 and 6 (supplementary futile-cycle tables).
- **Axioms**: Every declaration in `Papers.arxiv_2505_21900` depends exclusively on standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Illustrative figures and computational remarks**: Section 2 (Fig. 1), the numerical ODE
  trajectory plots in Section 4.1 (Fig. 2b,c,e,f) and Section 4.2 (Fig. 3b,c,e,f), and the
  computational-algebra commentary in Remarks 5.7–5.8 are expository motivation and numerical
  illustrations rather than formal mathematical claims.

## Module Structure

All declarations live in `namespace Papers.arxiv_2505_21900` and are re-exported by
[Papers/arxiv_2505_21900.lean](Papers/arxiv_2505_21900/).

| Source Reference | Topic | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sec. 3, Defs. 3.1–3.3 | CRNs, stoichiometric subspaces, mass-action ODEs | [ReactionNetwork.lean](Papers/arxiv_2505_21900/ReactionNetwork.lean) | `ChemicalReactionNetwork`, `toSimpleGraph`, `toMassActionNetwork`, `massActionRHS`, `stoichiometricSubspace`, `stoichiometricCompatibilityClass` |
| Sec. 5.1, Defs. 5.1–5.2 | Conservation laws, dose-response curves, aACR and ACR | [ReactionNetwork.lean](Papers/arxiv_2505_21900/ReactionNetwork.lean) | `RationalReactionSystem`, `IsConservationLaw`, `IsPositiveConservationLaw`, `HasWellDefinedDoseResponseAt`, `doseResponseCurve`, `AdmitsAACRAt`, `AdmitsACR` |
| Sec. 5.2, Lem. 5.4 & Rem. 5.5 | Asymptotic limits of roots of bivariate polynomials $P(x, \lambda)$ | [AsymptoticLimit.lean](Papers/arxiv_2505_21900/AsymptoticLimit.lean) | `tendsto_ereal_of_continuousOn_poly_eq_zero`, `tendsto_real_or_atTop_or_atBot_of_continuousOn_poly_eq_zero`, `tendsto_atTop_of_nonneg_of_forall_nonneg_ne_zero` |
| Sec. 5.2 & App. A.1, Thms. 5.3 & 5.6 & Rem. 5.5 | Structural existence of aACR from conservation laws; leading-coefficient criterion | [MainTheorems.lean](Papers/arxiv_2505_21900/MainTheorems.lean) | `exists_admitsAACRAt_of_positiveConservationLaw`, `admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`, `exists_admitsAACRAt_of_massActionNetwork`, `admitsAACRAt_of_massActionNetwork_leadingCoeff_eval_zero_ne_zero` |
| Sec. 3, Sec. 4.1 & App. A.2 (Fig. 2, Rem. A.1) | Two-species archetypal networks with exact ACR vs. aACR | [ArchetypalExamples.lean](Papers/arxiv_2505_21900/ArchetypalExamples.lean) | `archetypalCRN`, `archetypalSys`, `modifiedArchetypalCRN`, `modifiedArchetypalSys`, `archetypal_steadyState_decomposition`, `modifiedArchetypal_steadyState_decomposition`, `modifiedArchetypalStableVec_tendstoUniformly`, `modifiedArchetypalUnstableVec_tendstoUniformly` |
| Sec. 4.2 & Sec. 5.3 (Fig. 3) | *E. coli* EnvZ--OmpR networks, conservation laws, Theorem 5.3 corollaries | [EnvZOmpRDefs.lean](Papers/arxiv_2505_21900/EnvZOmpRDefs.lean) | `EnvZRates`, `envZUnmodifiedCRN`, `envZModifiedCRN`, `envZUnmodifiedSys`, `envZModifiedSys`, `envZAlphaX`, `envZAlphaY` |
| Sec. 5.4, Ex. 5.10 (Table 1) | Unmodified EnvZ--OmpR exact ACR of $Y_\mathrm{P}$, polynomials, 49-entry Table 1 | [EnvZOmpRUnmodified.lean](Papers/arxiv_2505_21900/EnvZOmpRUnmodified.lean) | `envZUnmodified_Yp_admitsACR`, `envZUnmodified_unique_posEquilibrium_of_pos`, `envZUnmodified_XPY_admitsAACRAt_of_X_via_poly`, `envZUnmodified_table1_classification` |
| Sec. 4.2 & Sec. 5.3 (Table 2) | Modified reversible EnvZ--OmpR non-ACR of $Y_\mathrm{P}$, cubic polynomial, 49-entry Table 2 | [EnvZOmpRModified.lean](Papers/arxiv_2505_21900/EnvZOmpRModified.lean) | `envZModified_Yp_lt_c`, `envZModified_Yp_not_admitsACR`, `envZModified_XTYP_admitsAACRAt_of_X_via_poly`, `envZModified_table2_classification` |
| Sec. 4.2, Sec. 6 & Supp. Secs. SM1.1, SM2.1.1, SM4 | Six-species futile cycle networks, conservation laws, Theorem 5.3 corollaries | [FutileCycleDefs.lean](Papers/arxiv_2505_21900/FutileCycleDefs.lean) | `FutileCycleRates`, `futileCycleUnmodifiedCRN`, `futileCycleModifiedCRN`, `futileAlpha1`, `futileAlpha2`, `futileAlpha3` |
| Sec. 4.2, Sec. 6 & Supp. Sec. SM2.1.1 | Unmodified futile cycle equilibrium uniqueness, non-ACR, polynomials, 36-entry table | [FutileCycleUnmodifiedEquilibria.lean](Papers/arxiv_2505_21900/FutileCycleUnmodifiedEquilibria.lean), [FutileCycleUnmodifiedTable.lean](Papers/arxiv_2505_21900/FutileCycleUnmodifiedTable.lean) | `futileCycleUnmodified_unique_posEquilibrium_of_pos`, `futileCycleUnmodified_not_admitsACR`, `futileCycleUnmodified_table_classification` |
| Sec. 4.2, Sec. 6 & Supp. Sec. SM4 | Fully reversible modified futile cycle equilibrium uniqueness, ratio bounds, non-ACR, 36-entry table | [FutileCycleModified.lean](Papers/arxiv_2505_21900/FutileCycleModified.lean) | `futileCycleModified_ratio_bounds`, `futileCycleModified_unique_posEquilibrium_of_pos`, `futileCycleModified_not_admitsACR`, `futileCycleModified_table_classification` |
| Sec. 5.1–5.4 | Formal counterexamples and sharp repairs for source statement discrepancies | [Errata.lean](Papers/arxiv_2505_21900/Errata.lean) | `counterexample_uniformAACR_threeSpeciesCRN`, `counterexample_pointwiseAACR_fourSpeciesCRN`, `envZLiteralPrintedRHS_ne_zero_of_printedSS`, `envZUnmodified_no_posEquilibrium_of_le_c` |

## Formalization Notes

This section documents three minor statement discrepancies observed when formalizing Hyukpyo Hong,
Diego Rojas La Luz, and Gheorghe Craciun, *Asymptotic Robustness in Biochemical Systems*
(`arXiv:2505.21900`, compiled source `main_arXiv_251031.tex`, dated `2025-11-01`): the quantifier
order between Definition 5.2 and Theorems 5.3 and 5.6, rate-constant subscript misprints in the
displayed ODEs of Example 5.10, and the $T_2 > c$ equilibrium existence domain in Example 5.10.
Each item below has a compiling counterexample on genuine mass-action networks in
[Errata.lean](Papers/arxiv_2505_21900/Errata.lean) and a sharp repaired theorem in [MainTheorems.lean](Papers/arxiv_2505_21900/MainTheorems.lean)
and [EnvZOmpRUnmodified.lean](Papers/arxiv_2505_21900/EnvZOmpRUnmodified.lean).

---

### 1. Quantifier Order Between Definition 5.2 and Theorems 5.3 and 5.6

- **Source location**: `main_arXiv_251031.tex`, Section 5.1, Definition 5.2 (lines 438–444), and
  Section 5.2, Theorem 5.3 (lines 466–469) and Theorem 5.6 (lines 540–544).
- **Description**: Definition 5.2 defines a species $X_j$ to admit asymptotic absolute concentration
  robustness (aACR) with respect to $X_i$ when there exists a positive constant $a_{i,j} > 0$
  independent of the baseline state $\mathbf{x}_0 \in \mathbb{R}^n_{>0}$ such that
  $\lim_{\lambda \to \infty} \overline{X}_j(\lambda) = a_{i,j}$ for every
  $\mathbf{x}_0 \in \mathbb{R}^n_{>0}$ (`AdmitsUniformAACR`). Both Theorem 5.3 (existence of an
  aACR species $X_j \in \Sigma$ for any positive conservation law with support $\Sigma$ and
  $X_i \notin \Sigma$) and Theorem 5.6 (aACR of a specific species $X_j \in \Sigma$ whenever the
  leading coefficient $q(x)$ of the annihilating polynomial $P(x, \lambda)$ does not vanish at
  $x = 0$) appeal to Definition 5.2 in their conclusions.
  - On the three-species reversible mass-action network $X_2 \rightleftharpoons X_3$ with unit rate
    constants and conservation law $X_2 + X_3$ supported on $\Sigma = \{X_2, X_3\}$
    (`threeSpeciesReversibleCRN`), every species $X_j \in \Sigma$ converges to
    $\frac{1}{2}(x_{0,2} + x_{0,3})$, which depends on $\mathbf{x}_0$ (and the annihilating
    polynomial $P(x, \lambda)$ and its leading coefficient $q(x) = 2x - (x_{0,2} + x_{0,3})$
    likewise depend on $\mathbf{x}_0$, with $q(0) \neq 0$ at every fixed
    $\mathbf{x}_0 \in \mathbb{R}^3_{>0}$); hence neither species in $\Sigma$ satisfies
    `AdmitsUniformAACR` (`counterexample_uniformAACR_threeSpeciesCRN`).
  - On the four-species mass-action network `fourSpeciesSwitchingCRN` with unit rate constants
    and conservation law $X_1 + X_2$ supported on $\Sigma = \{X_1, X_2\}$, $X_2$ vanishes as
    $\lambda \to \infty$ at $\mathbf{x}_{01} = (1, 1, 1, 3)$ while $X_1$ vanishes as
    $\lambda \to \infty$ at $\mathbf{x}_{02} = (1, 1, 1, 1)$, so no fixed $X_j \in \Sigma$
    admits even baseline-dependent aACR (`AdmitsPointwiseAACR`) across all
    $\mathbf{x}_0 \in \mathbb{R}^4_{>0}$ (`counterexample_pointwiseAACR_fourSpeciesCRN`).
- **Repaired statements**:
  - For Theorem 5.3, as established in its proof (`main_arXiv_251031.tex`, lines 791–806), for every
    baseline state $\mathbf{x}_0 \in \mathbb{R}^n_{>0}$ there exists a species $X_j \in \Sigma$
    whose steady-state limit $\lim_{\lambda \to \infty} \overline{X}_j(\lambda)$ exists in
    $(0, \infty)$ at $\mathbf{x}_0$:
    $$\forall \mathbf{x}_0 \in \mathbb{R}^n_{>0},\quad \exists X_j \in \Sigma,\quad \mathrm{AdmitsAACRAt}\ i\ j\ \mathbf{x}_0.$$
    This is proved in `exists_admitsAACRAt_of_positiveConservationLaw` (and
    `exists_admitsAACRAt_of_massActionNetwork`) in [MainTheorems.lean](Papers/arxiv_2505_21900/MainTheorems.lean).
  - Theorem 5.6 undergoes the same Definition 5.2 quantifier-order repair: at a fixed baseline state
    $\mathbf{x}_0 \in \mathbb{R}^n_{>0}$, if $X_j \in \Sigma$ and the leading coefficient $q(x)$ of
    an annihilating bivariate polynomial $P(x, \lambda)$ for $\overline{X}_j(\lambda)$ at
    $\mathbf{x}_0$ satisfies $q(0) \neq 0$, then $X_j$ admits pointwise-at-$\mathbf{x}_0$ aACR
    (`AdmitsAACRAt i j x₀`) rather than baseline-independent `AdmitsUniformAACR`. This is proved in
    `admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero` (and
    `admitsAACRAt_of_mvPoly_leadingCoeff_eval_zero_ne_zero`,
    `ChemicalReactionNetwork.admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`, and
    `admitsAACRAt_of_massActionNetwork_leadingCoeff_eval_zero_ne_zero`) in
    [MainTheorems.lean](Papers/arxiv_2505_21900/MainTheorems.lean).

---

### 2. Rate-Constant Subscript Misprints in the Displayed ODEs of Example 5.10

- **Source location**: `main_arXiv_251031.tex`, Section 5.4, Example 5.10 (displayed ODE system at
  lines 588–596, compared with the reaction network in Fig. 3a and the steady-state variety
  equations at lines 615–621).
- **Description**: In the displayed ODEs for the unmodified *E. coli* EnvZ--OmpR network
  (lines 588–596), the rate-constant labels are shifted relative to the network of Fig. 3a:
  $-(k_{-1} + k_{-1})[XT]$, $k_{-1}[XT]$ (in $d[X_\mathrm{P}]/dt$), $k_2[X_\mathrm{P}][Y]$,
  $k_3[X_\mathrm{P}Y]$, $k_{-3}[XT][Y_\mathrm{P}]$, and $k_4[XTY_\mathrm{P}]$ are written in
  place of $-(k_{-1} + k_2)[XT]$, $k_2[XT]$, $k_3[X_\mathrm{P}][Y]$, $k_4[X_\mathrm{P}Y]$,
  $k_5[XT][Y_\mathrm{P}]$, and $k_6[XTY_\mathrm{P}]$. As proved in
  `envZLiteralPrintedRHS_ne_zero_of_printedSS` in [Errata.lean](Papers/arxiv_2505_21900/Errata.lean), the literal printed
  right-hand side `envZLiteralPrintedRHS` does not vanish on the steady-state variety
  parameterization `envZPrintedSS` (lines 615–621) whenever $k_3 \neq k_4$ or
  $$\frac{k_2(k_{-5} + k_6)}{k_5 k_6} \neq \frac{k_{-1}(k_{-5} + k_4)}{k_{-3} k_4}.$$
- **Repaired statement**: Using the mass-action ODEs induced by the reaction network of Fig. 3a
  (`envZUnmodifiedCRN` and `envZUnmodifiedSys` in [EnvZOmpRDefs.lean](Papers/arxiv_2505_21900/EnvZOmpRDefs.lean)), every
  point on the steady-state variety `envZPrintedSS` is a genuine positive equilibrium
  (`envZUnmodifiedSys_isPositiveEquilibrium_printedSS` in [Errata.lean](Papers/arxiv_2505_21900/Errata.lean)).

---

### 3. Positive-Equilibrium Domain Restriction $T_2 > c$ in Example 5.10

- **Source location**: `main_arXiv_251031.tex`, Section 5.4, Example 5.10 (lines 618–665).
- **Description**: Every positive steady state of the unmodified EnvZ--OmpR network satisfies
  $[\overline{Y_\mathrm{P}}] = c := \frac{k_2(k_{-5} + k_6)}{k_5 k_6}$ and
  $[\overline{Y}], [\overline{X_\mathrm{P}Y}], [\overline{XTY_\mathrm{P}}] > 0$, which forces
  $$T_2 = [Y] + [Y_\mathrm{P}] + [X_\mathrm{P}Y] + [XTY_\mathrm{P}] > c.$$
  When varying $X_i \in \{X, XT, X_\mathrm{P}\}$, $T_2(\mathbf{x}_0 + \lambda \mathbf{e}_i) = T_2(\mathbf{x}_0)$
  is independent of $\lambda$. Hence, for any positive baseline state $\mathbf{x}_0 \in \mathbb{R}^7_{>0}$
  with $T_2(\mathbf{x}_0) \le c$, the compatibility class of $\mathbf{x}_0 + \lambda \mathbf{e}_i$
  contains no positive steady state for any $\lambda \in \mathbb{R}$
  (`envZUnmodified_no_posEquilibrium_of_le_c` and
  `envZUnmodifiedSys_not_hasWellDefinedDoseResponse` in [Errata.lean](Papers/arxiv_2505_21900/Errata.lean)).
- **Repaired statement**: Restricting baseline states $\mathbf{x}_0 \in \mathbb{R}^7_{>0}$ to
  satisfy $T_2(\mathbf{x}_0) > c$ when $X_i \in \{X, XT, X_\mathrm{P}\}$ (with no restriction
  needed when $X_i \in \{Y, Y_\mathrm{P}, X_\mathrm{P}Y, XTY_\mathrm{P}\}$) yields a unique
  positive steady state for all sufficiently large $\lambda$ and well-defined dose-response curves
  (`envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X` and
  `envZUnmodified_table1_classification` in [EnvZOmpRUnmodified.lean](Papers/arxiv_2505_21900/EnvZOmpRUnmodified.lean)).
