# Accuracy versus Predominance: Reassessing the Validity of the Quasi-Steady-State Approximation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kashvi Srivastava, Justin Eilertsen, Victoria Booth, and Santiago Schnell, *"Accuracy versus Predominance: Reassessing the validity of the quasi-steady-state approximation"* (`arXiv:2501.06406v2`, source in `sm145_6-preprint.tex`), built on canonical `Mathlib` and `PaperLib` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture assumptions.

> **Important Scope & Refutation Notice**: While all sound definitions, phase-plane dynamics, Fenichel/TFPV splittings, anti-funnel constructions (Theorems 1, 2, and 4), and rate error bounds (Proposition 1 [Eq. (35)], Proposition 2 [Eq. (44)], and Eqs. (45), (48), and (56)) are formalized faithfully under standard Lean axioms, **the literal unconditional finite-crossing claim of Theorem 3 (Section 5, Eq. (61), `arXiv:2501.06406v2`) is refuted** when $\gamma_{SP}(s_0) \le 0$ by `Papers.arxiv_2501_06406.thm3_unconditional_crossing_disproof` (`Papers.arxiv_2501_06406.thm3_counterexample_witness`), and sharp repaired variants (`thm3_crossing_gammaSP_of_gammaSP_pos`, `thm3_eventual_trapping_gammaSP`, `thm3_crossing_gammaSP_of_vanSlyke_lt`) are proved instead. Numerical ODE plots in Figures 1–6 are not numerically solved/rendered as plots in Lean; exact analytical parameter witnesses formalize the structural properties depicted in each figure. See [Formalization Notes](#formalization-notes) for details.

## Source & Attribution

- **Title**: *Accuracy versus Predominance: Reassessing the validity of the quasi-steady-state approximation*
- **Author(s)**: Kashvi Srivastava, Justin Eilertsen, Victoria Booth, Santiago Schnell
- **Copyright**: Copyright © 2025 Kashvi Srivastava, Justin Eilertsen, Victoria Booth, Santiago Schnell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06406 (`arXiv:2501.06406v2`); arXiv physics.chem-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Coverage

All paper-specific declarations live inside `namespace Papers.arxiv_2501_06406`, while the general Hubbard–West scalar anti-funnel theorem resides in `PaperLib`.

| Module | Source Sections / Results | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.Analysis.ODE.Antifunnel` | Section 3 (Definition 1, Theorem 1), Appendix A | `ODE.IsStrongLowerFenceOn`, `ODE.IsStrongUpperFenceOn`, `ODE.IsNarrowingAntifunnel`, `ODE.existsUnique_narrowing_antifunnel_solution`, `ODE.existsUnique_Ioi_antifunnel_solution`, `ODE.existsUnique_antifunnel_affine_witness`, `ODE.exists_narrowing_antifunnel_nonunique_counterexample` |
| `Papers.arxiv_2501_06406.Defs` | Sections 1, 3, 4, 5, Appendix F | `ksConst`, `vanSlykeConst`, `kmConst`, `epsRS`, `mmField`, `mmState`, `massActionDrift_michaelisMentenNetwork_mmState`, `mmSlope`, `originEigenPlus`, `originEigenMinus`, `slowSlope`, `gammaC`, `gammaS`, `alphaCS`, `gammaImproved`, `gammaSP`, `regionGamma`, `regionGammaCS`, `regionGamma0`, `regionGammaSP`, `sQSSARate`, `csRate`, `improvedQSSARate`, `spQSSARate`, `spQSSADc`, `spQSSATrueDc`, `phiBound`, `muBound`, `sStar`, `modifiedInitS` |
| `Papers.arxiv_2501_06406.PerturbationReductions` | Section 2 (Eqs. (16), (17), (19), (20)), Appendix E, Fig. 1 | `mmField_eq_smallE0_splitting`, `isNormallyHyperbolicEquilSet_smallE0CriticalManifold`, `smallE0_fenichel_reduction`, `mmField_eq_smallK2_splitting`, `isNormallyHyperbolicEquilSet_smallK2CriticalManifold`, `smallK2_fenichel_reduction`, `mmField_gammaSP_eq_spQSSA`, `spQSSATrueDc_sub_spQSSADc`, `originEigenRatio_taylor`, `misalignment_at_e₀_eq_kmConst`, `ambiguity_L476_witness`, `largeKm1_trivial_qssa`, `fig1_largeKm1_parameters` |
| `Papers.arxiv_2501_06406.PhasePlaneDynamics` | Section 3 (Eqs. (30)–(31)), Fig. 2 | `existsUnique_mmTraj`, `mmTraj`, `tendsto_mmTraj_zero`, `isPositivelyInvariant_regionGamma`, `exists_crossing_gammaC`, `tCross`, `exists_unique_analyticAt_fastSeparatrix`, `tendsto_slope_of_mem_regionGamma`, `tendsto_slope_mmTraj_atTop`, `mmJacobianZero`, `origin_eigenvector_slow`, `origin_eigenvector_fast`, `fig2_parameters_witness` |
| `Papers.arxiv_2501_06406.CalderSiegelAntifunnel` | Section 3 (Eq. (32) [$\alpha_{cs}$ fence], Eq. (34) [reduced rate], Proposition 1 [Eq. (35)]) | `alphaCS_deriv_zero`, `gammaC_lt_alphaCS_lt_gammaS`, `mmDs_on_alphaCS`, `alphaCS_strongLowerFence`, `isNarrowingAntifunnel_gammaCS`, `existsUnique_slowManifold_gammaCS_Ioi`, `isPositivelyInvariant_regionGammaCS_zero`, `prop_bound1`, `prop_bound1_deriv` |
| `Papers.arxiv_2501_06406.ReverseQSSAAndInitialData` | Section 4.2 (Eqs. (52)–(55)), Appendix F | `mmField_eq_rQSSA_splitting`, `erratum_L846_counterexample`, `not_isCkSubmanifold_rQSSACriticalSet`, `not_isNormallyHyperbolicEquilSet_rQSSACriticalSet`, `rQSSA_branch1_fenichel_reduction`, `rQSSA_branch2_fenichel_reduction`, `rQSSA_modified_initial_data`, `appendixF_modifiedInitS_unique`, `smallK2_fastFiber_convergence`, `erratum_appendixF_L1494_counterexample`, `erratum_slowp_not_tangent` |
| `Papers.arxiv_2501_06406.StandardQSSATrapping` | Section 4 (Theorem 2, Proposition 2 [Eq. (44)], Eqs. (45), (48), (49), (56)), Appendix B, Fig. 3 | `delta_gammaImproved_pos`, `gammaImproved_inward_lt_zero`, `isPositivelyInvariant_regionGamma0`, `mmTraj_mem_regionGamma0_of_ge_tCross`, `thm_trapping_gamma_0`, `fig3_parameters_witness`, `prop_substratebound`, `prop_substratebound_sbound`, `substratebound_EST`, `sbound_beats_ESW_at_high_e₀`, `substratebound_sbound2` |
| `Papers.arxiv_2501_06406.SlowProductPredominance` | Section 5 & Section 5.1 (Theorem 3 [Eq. (61), disproof & repairs], Theorem 4, Eqs. (67)–(68)), Appendices C & D, Figs. 4–6 | `appendixC_quartic_pos_of_lt_eight`, `gammaSP_inward_gt_zero`, `gammaSP_deriv_zero_lt_slowSlope`, `isPositivelyInvariant_regionGammaSP`, `thm3_counterexample_witness`, `thm3_unconditional_crossing_disproof`, `thm3_hypotheses_nonvacuous`, `thm3_crossing_gammaSP_of_gammaSP_pos`, `thm3_eventual_trapping_gammaSP`, `thm_slowproduct_slowManifold`, `predominance_rate_chain_of_mem_regionGammaSP`, `predominance_rate_chain_traj`, `origin_slope_error_comparison`, `fig4_parameters_witness`, `fig5_parameters_witness`, `fig6_parameters_witness` |
| `Papers.arxiv_2501_06406` | Umbrella module (`Papers/arxiv_2501_06406.lean`) | Re-exports all seven paper modules |

## Formalization Notes

Four mathematical discrepancies in `arXiv:2501.06406v2` are documented below, each accompanied by compiling Lean counterexamples and repaired theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Theorem 3 (Section 5, Eq. (61))**: Unconditional finite-time crossing of $\gamma_{SP}$ fails when $\gamma_{SP}(s_0) \le 0$ (`thm3_unconditional_crossing_disproof`).
2. **Equation (19) (Section 2.2) and its restatement in Appendix F**: The stated $\dot{c}$ component `spQSSADc` equals $\dot{c}(s, \gamma_{SP}(s))$ rather than the Fenichel tangent projection `spQSSATrueDc` onto $T S_0$ (`erratum_slowp_not_tangent`).
3. **Equation (52b) (Section 4.2 perturbed $\dot{c}$ equation)**: Missing factor $c$ in $-\varepsilon \widehat{k}_{-1} - \varepsilon \widehat{k}_2$ (`erratum_L846_counterexample`).
4. **Appendix F modified substrate root**: Missing factor $4$ before $s_0 K_S$ in the discriminant (`erratum_appendixF_L1494_counterexample`).

A fifth note records that Appendix D proves $\gamma_{SP}'(0) < m$ under $k_2 < k_1 e_0$, whereas `gammaSP_deriv_zero_lt_slowSlope` establishes it for all positive rate parameters.

### 1. Theorem 3 (Section 5, Eq. (61)): Unconditional Finite-Time Crossing of $\gamma_{SP}$

- **Compiled location**: Section 5, Theorem 3 / Eq. (61) (`sm145_6-preprint.tex:1007-1013`, `arXiv:2501.06406v2`); also invoked in Section 5.1 (`sm145_6-preprint.tex:1110-1116`).
- **Compiled statement**: For the Michaelis–Menten mass-action system (Eqs. (2a)–(2b)) with initial condition $(s, c)(0) = (s_0, 0)$ ($s_0 > 0$, positive kinetic constants $k_1, k_{-1}, k_2, e_0, s_0 > 0$) and $e_0 < 8 K_S$, there exists a finite time $t_{\mathrm{cross\_sp}} > 0$ at which the trajectory $(s, c)(t)$ crosses $c = \gamma_{SP}(s)$ and remains in $\Gamma_{SP}$ for all $t \ge t_{\mathrm{cross\_sp}}$.
- **Discrepancy**: The proof argues by contradiction using $\gamma_{SP}'(0) < m$ (Eq. (63)) to exclude solutions remaining below $\gamma_{SP}(s)$ all the way to $(0, 0)$, which implicitly presupposes that $(s_0, 0)$ begins strictly below $c = \gamma_{SP}(s)$ (equivalently, $\gamma_{SP}(s_0) > 0$). Whenever $\gamma_{SP}(s_0) \le 0$—which happens for every $s_0 > 0$ if $e_0 \le K$, and also in the first quadrant when $K < e_0 < 8 K_S$, $K^2 > 4 K_S e_0$, and $(K_S + s_0)^2 - K(K_S + s_0) + K_S e_0 \le 0$—the initial point $(s_0, 0)$ already belongs to $\Gamma_{SP}$. Positive invariance of $\Gamma_{SP}$ and strict positivity of $c(t)$ for $t > 0$ then keep $c(t) > \gamma_{SP}(s(t))$ whenever $\gamma_{SP}(s(t)) \le 0$, so the trajectory never crosses $\gamma_{SP}$.
- **Counterexample & non-vacuity in Lean**:
  - `Papers.arxiv_2501_06406.thm3_counterexample_witness` (`Papers/arxiv_2501_06406/SlowProductPredominance.lean`): at $(k_1, k_{-1}, k_2, e_0, s_0) = (1, 1, 10, 1, 1)$, all standing hypotheses and $e_0 = 1 < 8 = 8 K_S$ hold, `mmTraj 1 1 10 1 1 0 0 ∈ regionGammaSP 1 1 10 1` ($(1, 0) \in \Gamma_{SP}$), and $\gamma_{SP}(s(t)) < 0 < c(t)$ for all $t > 0$, so $(s(t), c(t))$ never crosses $\gamma_{SP}$.
  - `Papers.arxiv_2501_06406.thm3_unconditional_crossing_disproof` (`Papers/arxiv_2501_06406/SlowProductPredominance.lean`): proves the negation of the literal universal crossing statement.
  - `Papers.arxiv_2501_06406.thm3_hypotheses_nonvacuous` (`Papers/arxiv_2501_06406/SlowProductPredominance.lean`): verifies joint satisfiability at $(1, 1, 1, 6, 2)$ where $e_0 < 8 K_S$ and $\gamma_{SP}(s_0) > 0$ ($\gamma_{SP}(2) > 0$).
- **Downstream results not formalized**: Any unconditional finite-time crossing assertion for `(s₀, 0)` with arbitrary `s₀ > 0` under `e₀ < 8 K_S`, including the unconditional crossing invocation in Section 5.1 (Eq. (67)) for arbitrary $s_0 > s^*$ when $K^2 > 4 K_S e_0$ (where $\gamma_{SP}(s_0) \le 0$ can still occur).
- **Repairs**:
  - `Papers.arxiv_2501_06406.thm3_crossing_gammaSP_of_gammaSP_pos`: proves existence of a finite crossing time $t_{\mathrm{cross\_sp}} > 0$ and trapping in $\Gamma_{SP}$ under the sharp additional condition `0 < gammaSP k₁ km₁ k₂ e₀ s₀` ($\gamma_{SP}(s_0) > 0$).
  - `Papers.arxiv_2501_06406.thm3_eventual_trapping_gammaSP`: proves unconditional eventual trapping ($\exists t_0 \ge 0,\; \forall t \ge t_0,\; \mathrm{traj}(t) \in \Gamma_{SP}$) for all positive parameters satisfying $e_0 < 8 K_S$.
  - `Papers.arxiv_2501_06406.thm3_crossing_gammaSP_of_vanSlyke_lt`: proves automatic crossing and trapping whenever $K < e_0 < 8 K_S$ and $s_0 \le s^*$.
  - `Papers.arxiv_2501_06406.predominance_rate_chain_traj`: establishes the Section 5.1 trajectory predominance rate chain (Eq. (67)) with the explicit hypothesis `0 < gammaSP k₁ km₁ k₂ e₀ s₀`, alongside `Papers.arxiv_2501_06406.predominance_rate_chain_of_mem_regionGammaSP` (pointwise rate chain on $\Gamma_{SP}$ for $s \le s^*$).
  - Note that **Theorem 4** (Section 5) does **not** depend on Theorem 3's crossing claim—it relies solely on positive invariance of $\Gamma_{SP}$ (`isPositivelyInvariant_regionGammaSP`) and the Hubbard–West anti-funnel theorem—and is formalized unconditionally for $e_0 < 8 K_S$ in `Papers.arxiv_2501_06406.thm_slowproduct_slowManifold`.

### 2. Equation (19) (Section 2.2) and its Appendix F Restatement: Non-Tangency of the Slow-Product $\dot{c}$ Component

- **Compiled location**: Section 2.2, Eq. (19) (`sm145_6-preprint.tex:410-414`) and its restatement in Appendix F (`sm145_6-preprint.tex:1472-1476`, `arXiv:2501.06406v2`).
- **Compiled statement**: Reports the Fenichel reduction for the small-$k_2$ TFPV $p^* = (e_0, k_1, k_{-1}, 0)^T$ on $S_0 = \{(s, \gamma_s(s))\}$ as
  $$\begin{pmatrix} \dot{s} \\ \dot{c} \end{pmatrix} = -\frac{k_2 e_0 s (K_S + s)}{K_S e_0 + (K_S + s)^2} \begin{pmatrix} 1 \\ \frac{K_S e_0 - K(K_S + s)}{(K_S + s)^2} \end{pmatrix}.$$
- **Discrepancy**: Projecting the perturbation field $f_1(s, \gamma_s(s)) = (0, -\widehat{k}_2 \gamma_s(s))$ onto $T_{(s, \gamma_s(s))} S_0 = \mathrm{span}\{(1, \gamma_s'(s))\}$ along $\mathrm{im}\, D_1 f_0(s, \gamma_s(s)) = \mathrm{span}\{(-1, 1)\}$ produces $\dot{c} = \gamma_s'(s)\dot{s}$ with numerator $K_S e_0$ (`spQSSATrueDc`) rather than $K_S e_0 - K(K_S + s)$ (`spQSSADc`). Thus the compiled vector in Eq. (19) is not tangent to $S_0$. Instead, `spQSSADc` equals the vertical component $\dot{c}(s, \gamma_{SP}(s))$ of the full mass-action vector field evaluated along $c = \gamma_{SP}(s)$, differing from the true Fenichel projection by $-\frac{K k_2 e_0 s}{K_S e_0 + (K_S + s)^2} = O(k_2^2)$.
- **Counterexample & repair in Lean**:
  - `Papers.arxiv_2501_06406.erratum_slowp_not_tangent` (`ReverseQSSAAndInitialData.lean`): at `(1, 1, 1, 1, 1)`, proves `(spQSSARate 1 1 1 1 1, spQSSADc 1 1 1 1 1) ∉ Dynamics.geomTangentSubspace 1 (smallK2CriticalManifold 1 1 1) (1, gammaS 1 1 1 1)` while `(spQSSARate 1 1 1 1 1, spQSSATrueDc 1 1 1 1 1)` lies in that tangent subspace.
  - `Papers.arxiv_2501_06406.smallK2_fenichel_reduction`, `mmField_gammaSP_eq_spQSSA`, `spQSSATrueDc_sub_spQSSADc`, and `spQSSATrueDc_sub_spQSSADc_bound` (`PerturbationReductions.lean`) formalize the exact tangent projection, the $\gamma_{SP}$ evaluation identity, and the $O(k_2^2)$ difference bound.

### 3. Equation (52b) (Section 4.2 Perturbation ODE): Missing Factor $c$ in $\dot{c}$

- **Compiled location**: Section 4.2, Eq. (52b) (`sm145_6-preprint.tex:846`, `arXiv:2501.06406v2`).
- **Compiled statement**: Writes the reverse-QSSA perturbation equation as
  $$\dot{c} = k_1(e_0 - c)s - \varepsilon \widehat{k}_{-1} - \varepsilon \widehat{k}_2.$$
- **Discrepancy**: Substituting $k_{-1} = \varepsilon \widehat{k}_{-1}$ and $k_2 = \varepsilon \widehat{k}_2$ into the mass-action equation (Eq. (2b)) yields $\dot{c} = k_1(e_0 - c)s - \varepsilon \widehat{k}_{-1} c - \varepsilon \widehat{k}_2 c$. Omitting the factor $c$ shifts the $\dot{c}$ component everywhere away from $c = 1$ and destroys the equilibrium at $(0, 0)$.
- **Counterexample & repair in Lean**:
  - `Papers.arxiv_2501_06406.erratum_L846_counterexample` (`ReverseQSSAAndInitialData.lean`): verifies `rQSSABuggyField 1 1 1 1 1 (0, 0) = (0, -2) ≠ (0, 0) = mmField 1 1 1 1 (0, 0)` and proves strict discrepancy along the entire $s$-axis $(s, 0)$ for all $\varepsilon, \widehat{k}_{-1}, \widehat{k}_2 > 0$.
  - `Papers.arxiv_2501_06406.mmField_eq_rQSSA_splitting` (`ReverseQSSAAndInitialData.lean`) formalizes the exact corrected splitting, on which the downstream Fenichel reductions Eqs. (55) and (54) (`rQSSA_branch1_fenichel_reduction`, `rQSSA_branch2_fenichel_reduction`) are proved.

### 4. Appendix F Modified Substrate Formula: Missing Factor $4$ in Discriminant

- **Compiled location**: Appendix F (`sm145_6-preprint.tex:1494`, `arXiv:2501.06406v2`).
- **Compiled statement**: Solves $s + \frac{e_0 s}{K_S + s} = s_0$ and prints
  $$\tilde{s} = \frac{1}{2}\left(s_0 - e_0 - K_S + \sqrt{(s_0 - e_0 - K_S)^2 + s_0 K_S}\right).$$
- **Discrepancy**: Clearing denominators in $s(K_S + s) + e_0 s = s_0(K_S + s)$ yields the quadratic $s^2 - (s_0 - e_0 - K_S)s - s_0 K_S = 0$, whose positive root has discriminant $(s_0 - e_0 - K_S)^2 + 4 s_0 K_S$, missing the factor $4$ before $s_0 K_S$.
- **Counterexample & repair in Lean**:
  - `Papers.arxiv_2501_06406.erratum_appendixF_L1494_counterexample` (`ReverseQSSAAndInitialData.lean`): at $(k_1, k_{-1}, e_0, s_0) = (1, 1, 1, 1)$, proves that `paperAppendixFInitS 1 1 1 1` is strictly smaller than the true root `modifiedInitS 1 1 1 1` and fails `s + γ_s(s) = 1`.
  - `Papers.arxiv_2501_06406.appendixF_modifiedInitS_unique` (`ReverseQSSAAndInitialData.lean`) proves existence and uniqueness of the positive root `modifiedInitS`, used in `smallK2_fastFiber_convergence`.

### Generalization Notes

- **Appendix D (`sm145_6-preprint.tex:1363`)**: The proof of $\gamma_{SP}'(0) < m$ assumes $k_2 < k_1 e_0$ (to ensure positivity of the non-radical side before squaring when $k_1 e_0 > k_{-1}$). As formalized in `Papers.arxiv_2501_06406.gammaSP_deriv_zero_lt_slowSlope` (`SlowProductPredominance.lean`), $\gamma_{SP}'(0) < m$ holds unconditionally for all $k_1, k_{-1}, k_2, e_0 > 0$.

## Build & Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.ODE.Antifunnel Papers.arxiv_2501_06406
lake exe axioms --module PaperLib.Analysis.ODE.Antifunnel
lake exe axioms --module Papers.arxiv_2501_06406
```
