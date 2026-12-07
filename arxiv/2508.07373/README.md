# Formalization of `arXiv:2508.07373v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalizing Rusiru Gambheera and Daniel Vallières, *Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and $L$-functions* (`arXiv:2508.07373v1`), revealed two places in the compiled preprint (`Ihara_Zeta_function_approach.tex`) where a displayed formula or statement fails as written under the paper's standing assumptions.

1. **Missing nonvanishing condition at low-level roots in Lemma 2.13 (`\label{useful_p_s}`, lines 497–515 of `Ihara_Zeta_function_approach.tex`)**:
   - **Preprint statement**: For any nonzero power series $P(T) \in \mathbb{Z}_p\llbracket T \rrbracket$ with Iwasawa invariants $\mu = \mu(P)$ and $\lambda = \lambda(P)$, Lemma 2.13 asserts that there exists $\nu \in \mathbb{Z}$ such that for sufficiently large $n$,
     $$\sum_{j=0}^{n} \sum_{\substack{\zeta \in \mu_{p^n} \\ \mathrm{ord}(\zeta) = p^j}} \mathrm{ord}_p(P(\zeta - 1)) = \mu p^n + \lambda n + \nu.$$
   - **Why it fails**: Although the valuation estimate `(2.13)` guarantees $P(\zeta - 1) \neq 0$ whenever $j \ge 1$ and $\lambda(P) < \varphi(p^j)$, the nonzero series $P$ can still vanish at $\zeta - 1$ for finitely many low-level $p$-power roots of unity ($j = 0$, i.e. $\zeta = 1$, or $1 \le j$ with $\varphi(p^j) \le \lambda(P)$), making $\mathrm{ord}_p(P(\zeta - 1)) = \infty$ and forcing the finite sum from $j = 0$ to equal $\infty$ for every $n$.
   - **Counterexamples formalized** (`Papers/arxiv_2508_07373/PadicSeriesVal.lean`):
     - `useful_p_s_counterexample_X`: $P(T) = T \in \mathbb{Z}_p\llbracket T \rrbracket$ is nonzero and vanishes at $\zeta = 1$ ($j = 0$), so the sum from $j = 0$ equals $\top$ ($\infty$) for all $n \ge 0$.
     - `useful_p_s_counterexample_cyclotomic`: $P(T) = \Phi_p(1 + T) \in \mathbb{Z}_p\llbracket T \rrbracket$ even has nonzero constant term $P(0) = p$, yet vanishes at every primitive $p$-th root of unity ($j = 1$), so the sum from $j = 0$ equals $\top$ for all $n \ge 1$.
   - **Adjusted formulation formalized**: Adding the nonvanishing hypothesis $P(\zeta - 1) \neq 0$ on the summed $p$-power roots yields `useful_p_s_from` (starting from any $j_0 \ge 1$) and `useful_p_s` (starting from $j = 0$) in `Papers/arxiv_2508_07373/PadicSeriesVal.lean`, both proved unconditionally with $\nu \in \mathbb{Z}$ via cyclotomic resultant integrality (`sum_padicOrd_primitiveRoots_eq_int`). (In the proof of Proposition 6.11 (`unr_i`), this gap does not affect the application because the sum there only runs over $n_1 < j \le n$, and Proposition 6.11 includes the nonvanishing/large-$n$ regime implicitly via `unr_i`.)

2. **Missing $+ \mathbf{Q} u^2$ term in the display for $\eta_{(Y_H, \Gamma)}(u)$ preceding `(4.15)` (line 1280 of `Ihara_Zeta_function_approach.tex`)**:
   - **Preprint statement**: In §4.6 just before `(4.15)`, with $\mathbf{A} = \begin{pmatrix} 0 & N_\Gamma \\ N_\Gamma & 0 \end{pmatrix}$ and $\mathbf{Q} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{C}[\Gamma]$ (where $\Gamma = \{1, a\} \cong \mathbb{Z}/2\mathbb{Z}$ and $N_\Gamma = 1 + a$ satisfies $N_\Gamma^2 = 2 N_\Gamma$), the preprint writes
     $$\eta_{(Y_H, \Gamma)}(u) = 1 - 2 N_\Gamma u^2 \in \mathbb{C}[\Gamma][u].$$
   - **Why it fails**: By Definition 4.3, $\eta_{(Y_H, \Gamma)}(u) = \det(\mathbf{I} - \mathbf{A} u + \mathbf{Q} u^2)$, which evaluates to
     $$\det \begin{pmatrix} 1 + u^2 & -N_\Gamma u \\ -N_\Gamma u & 1 + u^2 \end{pmatrix} = (1 + u^2)^2 - N_\Gamma^2 u^2 = 1 + (2 - 2 N_\Gamma) u^2 + u^4 = 1 - 2 a u^2 + u^4.$$
     The preprint omitted the $+ \mathbf{Q} u^2$ matrix term when expanding the $2 \times 2$ determinant.
   - **Counterexample & repair formalized** (`Papers/arxiv_2508_07373/EquivariantInductionEx.lean`):
     - `ex222_equivEta_quotient_ne_paper_display`: proves $\eta_{(Y_H, \Gamma)}(u) \neq 1 - 2 N_\Gamma u^2$ (the $u^4$ coefficient is $1 \neq 0$).
     - `ex222_equivEta_quotient`: proves the exact formula $\eta_{(Y_H, \Gamma)}(u) = 1 - 2 a u^2 + u^4$, and `failure_inf` proves `(4.15)` ($\pi_H(\eta_{(Y, G)}(u)) = 1 - 4 a u^2 + 3 u^4 \neq \eta_{(Y_H, \Gamma)}(u)$) faithfully using the true polynomial.

## Source & Attribution

- **Title**: *Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and $L$-functions*
- **Author(s)**: Rusiru Gambheera, Daniel Vallières
- **Copyright**: Copyright © 2025 Rusiru Gambheera, Daniel Vallières (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07373 (`arXiv:2508.07373v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100%** of the compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and examples in `Ihara_Zeta_function_approach.tex` (up to `\end{document}`, excluding the removed `\begin{comment}...\end{comment}` draft block at lines 2168–2224) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses. Every declaration resides in `namespace Papers.arxiv_2508_07373` on shared canonical carriers (`TauCeti.SerreGraph`, `TauCeti.Iwasawa`, `Mathlib`, and `PaperLib`). Two minor mathematical inaccuracies identified in `arXiv:2508.07373v1` (a missing nonvanishing hypothesis on low-level roots in Lemma 2.13 and a missing `+ Q u^2` term in a display preceding `(4.15)`) are documented with counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Formalized Contents |
|---|---|---|
| [`Papers.arxiv_2508_07373`](Papers/arxiv_2508_07373/) | — | Root barrel exporting all 23 leaf modules |
| [`ModuleSeries`](Papers/arxiv_2508_07373/ModuleSeries.lean) | §2.1.1 | `ModulePoly`, `ModulePowerSeries`, `omegaPoly` (Thm 2.1), `compBaseChange` (Prop 2.2), `omegaPowerSeries` (Thm 2.3) |
| [`ExpProjectiveDet`](Papers/arxiv_2508_07373/ExpProjectiveDet.lean) | §2.1.2–§2.2 | `expPowerSeries`, `logPowerSeries`, `expLogHomeomorph` (Prop 2.4), `powerSeriesPow` (Prop 2.5), `det_expMatrixPowerSeries` (Thm 2.6), `hsRank`, `silvester_fin_block_det` (Thm 2.7) |
| [`GroupRepPerm`](Papers/arxiv_2508_07373/GroupRepPerm.lean) | §2.3–§2.4 | `DualChars`, `charAlgHom`, `charIdem`, `subgroupNorm`, `subgroupIdem`, Lemma 2.8, Maschke projectivity, `PermModule`, Lemma 2.9, Cor 2.10, `PermSupplement`, Prop 2.11 |
| [`PadicSeriesVal`](Papers/arxiv_2508_07373/PadicSeriesVal.lean) | §2.5 | `padicOrd`, `useful_r_t` (Lem 2.12), `evalAtRootSubOne`, `(2.13)`, sharp `useful_p_s_from` & `useful_p_s` (Lem 2.13) + counterexamples |
| [`SerreGraphLaplacian`](Papers/arxiv_2508_07373/SerreGraphLaplacian.lean) | §3.1–§3.3 | `valency`, orientations, `BranchedCover`, `eulerChar`, `eul_form` (Prop 3.2), `riemann_hurwitz` (Thm 3.3), `laplacianOp`, `laplacianMatrix`, `spanningTreeCount`, Kirchhoff theorem, `ses_laplacian`, `det_laplacianOp_eq_zero` |
| [`IharaHashimoto`](Papers/arxiv_2508_07373/IharaHashimoto.lean) | §3.4 | `IsProperReducedClosed`, `numReducedClosedPaths`, `iharaZeta`, `iharaHPoly`, `iharaCFactor`, `derivation_det`, `ihara` (Thm 3.4), `hashimoto` (Thm 3.5) |
| [`GraphActionsVoltage`](Papers/arxiv_2508_07373/GraphActionsVoltage.lean) | §4.1–§4.2 | `IsSerreGraphAction`, `ActsWithoutInversion`, `ActsFreelyOnDarts`, `quotientGraph`, `quotientBranchedCover`, `IsVoltageAssignment`, `voltageGraph`, `voltageBranchedCover`, `(4.1)` `quotientVoltageGraphIso` |
| [`EquivariantGraph`](Papers/arxiv_2508_07373/EquivariantGraph.lean) | §4.3–§4.4 | `EquivChain0`, `EquivChain1`, `equivBoundaryMap`, `hsRank_permModule`, `equivEulerChar` (Def 4.1), `exp_equi_euler_char` (Thm 4.2), `equivDeltaPoly`, `equivEta`, `equivGamma`, `equivIharaZeta` (Def 4.3) |
| [`EquivariantExplicit`](Papers/arxiv_2508_07373/EquivariantExplicit.lean) | §4.5 | Explicit equivariant `𝐀`/`𝐐` matrices, `equivDeltaMatrix`, `equi_exp` (Thm 4.6), Example 4.7 (`ex11`), `ex11_equivEta` |
| [`EquivariantInduction`](Papers/arxiv_2508_07373/EquivariantInduction.lean) | §4.6 | Induction/projection for equivariant zeta functions (`ind_really` Thm 4.12, Rem 4.8 & Lems 4.9–4.11) |
| [`EquivariantInductionEx`](Papers/arxiv_2508_07373/EquivariantInductionEx.lean) | §4.6 | Example 4.13 (`ex222`), exact display & formalization note refutation `ex222_equivEta_quotient_ne_paper_display`, equivariant inflation counterexample `(4.15)` (`failure_inf`) |
| [`ArtinEulerSigma`](Papers/arxiv_2508_07373/ArtinEulerSigma.lean) | §5.1–§5.2 | `artinEulerChar` (Def 5.1), `art_eul_char` (Thm 5.2), `sigmaMap`, Props 5.3–5.5, `IndModule` |
| [`ArtinLFunction`](Papers/arxiv_2508_07373/ArtinLFunction.lean) | §5.3 | `iharaLFunction` (Def 5.7), `dep` (Thm 5.8), `art_c` (Thm 5.9), `useful_c_d` (Prop 5.10), `three_term` (Cor 5.11), character expansions |
| [`ArtinFormalism`](Papers/arxiv_2508_07373/ArtinFormalism.lean) | §5.2–§5.4 | `useful_for_induction` (Thm 5.6), Example 5.12 (`ex22`), Thms 5.13–5.14, Cor 5.15, Rem 5.16, Lem 5.17, Cor 5.18, §5.4 examples |
| [`VoltageZakharov`](Papers/arxiv_2508_07373/VoltageZakharov.lean) | §6.2 | `voltageAdjMatrix`, `voltageNormMatrix`, `voltageXiPoly` (Def 6.5), `voltageZPoly`, `UnramifiedFor`, `eval_one_artinHChar_voltage`, `link_zak` (Thm 6.6), `link_zak_unramified`, §6.2 example |
| [`ZpVoltageTower`](Papers/arxiv_2508_07373/ZpVoltageTower.lean) | §6.3 | `ZpVoltageTower`, `levelGraph`, `levelTransitionCover`, `binomialUnitHom`, `unramifiedPowerSeries`, `unramifiedPowerSeries_ne_zero` |
| [`TowerCharEval`](Papers/arxiv_2508_07373/TowerCharEval.lean) | §6.1, §6.3–§6.4 | `order_of_van_poly`, `order_of_van` (Prop 6.1), `eulerChar_levelGraph_eq`, `ec_i` (Prop 6.8), `levelCharsOfOrder`, `tc_i_poly_exists`, `ram_i_eval_single`, `ram_i_prod_eq_monomial`, `lambda_analytic_sum` `(6.13)`, `unr_i_eval_eq` |
| [`BranchedZpTower`](Papers/arxiv_2508_07373/BranchedZpTower.lean) | §6.1, §6.3–§6.4 | `order_of_vanishing` (Thm 6.2), `ess_pr` (Cor 6.3), `starting_pt` `(6.4)`, `tc_i` (Prop 6.9), `ram_i` (Prop 6.10), `unr_i` (Prop 6.11), `main` (Thm 6.12), `lambda_explicit` (Rem 6.13), `tcRatPoly`, `lambda0_eq`, `lambda0_asymptotic_eq` (Cor 6.16) |
| [`PicardTowerLimit`](Papers/arxiv_2508_07373/PicardTowerLimit.lean) | §6.4 | `Pic`, `Pic0`, `card_pic0_eq_spanningTreeCount`, projective transition system of `Pic^0(X_n)[p^∞]` |
| [`IwasawaMainConjecture`](Papers/arxiv_2508_07373/IwasawaMainConjecture.lean) | §6.4 | `Pic0Lambda` (Def 6.14), `main_conjecture` (Thm 6.15), `(6.12)` `mu_Pic0Lambda_eq` & `lambda_algebraic` |
| [`TowerExamples`](Papers/arxiv_2508_07373/TowerExamples.lean) | §7 | Reusable two-vertex tower helpers and Example 7.1 ($p = 2$, $n_1 = k_1 = 2$, $\mathrm{ord}_2(\kappa(X_n)) = 3n - 1$) |
| [`TowerExamplesP3`](Papers/arxiv_2508_07373/TowerExamplesP3.lean) | §7 | Example 7.2 ($p = 3$, $n_1 = k_2 = 1$, $\mu = 0, \lambda = 2$, $\mathrm{ord}_3(\kappa(X_n)) = 2n - 1$) |
| [`TowerExamplesP3Ex3`](Papers/arxiv_2508_07373/TowerExamplesP3Ex3.lean) | §7 | Example 7.3 ($p = 3$, $n_1 = k_2 = 1$, $\mu = 1, \lambda = 2$, $\mathrm{ord}_3(\kappa(X_n)) = 3^n + 2n - 1$) |
