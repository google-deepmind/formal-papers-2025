# Formalization of `arXiv:2507.06551`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption via Integral Method with Variational Limit"* (`arXiv:2507.06551v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption via Integral Method with Variational Limit*
- **Author(s)**: He Liu, Xiongbo Zheng, Xiaole Li, Mingze Ji
- **Copyright**: Copyright © 2025 He Liu, Xiongbo Zheng, Xiaole Li, Mingze Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06551 (`arXiv:2507.06551v1`, `2025-07-09`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verified Repairs

This formalization establishes every mathematical definition, variational-limit identity, stencil consistency expansion, discrete operator inequality, mass conservation law, stability theorem, convergence theorem, discrete existence theorem, and model/example verification from `Manuscript.tex` under standard Lean axioms.

Several statement and proof discrepancies identified in the manuscript are repaired in the main theorems and accompanied by explicit counterexample theorems in [`Papers/arxiv_2507_06551/ErrataCounterexamples.lean`](Papers/arxiv_2507_06551/ErrataCounterexamples.lean) (detailed in [Formalization Notes](#formalization-notes)):

1. **Lemma 4.1 coercivity constant**: `coercivityRadius` uses $R_a = a_0 - 2|a_1| - 2|a_2|$ matching the standing stability condition (`Manuscript.tex:818`), repairing the un-absoluted expression in Lemma 4.1 (`Manuscript.tex:869`).
2. **Truncation error $h^8$ terms and Appendix A expansions**: `VariationalLimit.lean` proves the exact $h^8$ leading-order terms in Eq. (10) and Eq. (12) and the corrected Appendix A expansions of $\mathcal{H}(m)w_i$ and $\delta(m)w_i$ without spurious factors of $h$.
3. **HOS4 parameter pairing**: `hos4_convergence` and admissibility witnesses use the unswapped parameter pairs `(hos4StagM, hos4StagA2)` and `(hos4NodeM, hos4NodeA2)` (`Manuscript.tex:587-592`) rather than the swapped summary in Section 5 (`Manuscript.tex:1231-1232`).
4. **Uniform-in-$h$ stability and convergence**: `periodic_stability`, `periodic_stability_sharp`, `periodic_stability_succ`, and `periodic_convergence_of_residuals` add the sharp parameter hypothesis $m^2 < 7/2$ (satisfied by all schemes `HOS1`–`HOS4`), use $L_u = \max |u|$ and $L_{u'} = \max |u'|$, retain Eq. (24) at $n = 0$, and avoid $O(h^{-2})$ and $O(\Delta t^{-1})$ gaps via discrete Fourier comparison (`gridNormSq_nodeDiffOp_mul_le`) and cumulative error summation.
5. **`HOS2-D` left-boundary index**: `hos2dStagDiffCellToNodeHat` assigns the left-boundary stencil of $\hat{\delta} w_{i+\lambda}$ at $\lambda = 0$ (`Manuscript.tex:795`) to $i = 1$ rather than $i = 0$.

Section 5 numerical tables and parameter-sweep / soil-column plots (Tables 1–6 and Figures 4–6, computed numerically via Newton iterations in the preprint) are not re-executed as floating-point runs; instead, the analytical model assumptions, `(H1)`–`(H4)` admissibility, exact PDE identities (`ex1`, `ex3`, `ex5`), regularized Freundlich isotherm error bounds (`ex4`), Crank–Nicolson and Euler mass conservation identities (`mass_conservation`, `crankNicolson_mass_conservation`, `massError_eq_zero`), unconditional global discrete solvability (`exists_periodicSchemeSolution`), and joint stability/convergence admissibility (`ex1_stability_admissible`, `ex1_convergence_admissible`) are proved formally.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_06551`, exported by [`Papers/arxiv_2507_06551.lean`](Papers/arxiv_2507_06551/):

- [`Papers/arxiv_2507_06551/Defs.lean`](Papers/arxiv_2507_06551/Defs.lean): Equilibrium adsorption isotherms (`linearIsotherm`, `langmuirIsothermSigned`, `freundlichIsothermSigned`, `adsorptionTerm`), assumptions `(H1)`–`(H4)` (`IsModelH1`–`IsModelH4`), IMVL triple integral (`imvlInt`) and moments, 4-parameter stencil weights (`coeffA*`, `coeffD*`, `coeffB*`), continuous stencil operators, `HOS1`–`HOS4` parameters, periodic grid spaces `ZMod J → ℝ` (`[NeZero J]`), discrete circulant operators (`avgOp`, `nodeDiffOp`, `stagDiffCellToNodeOp`, `stagDiffNodeToCellOp`), and fully discrete scheme predicates (`IsPeriodicSchemeSolution`, `IsPeriodicFirstOrderSolution`).
- [`Papers/arxiv_2507_06551/VariationalLimit.lean`](Papers/arxiv_2507_06551/VariationalLimit.lean): IMVL integral calculus, Lemma 3.1 (`imvlInt_taylor_remainder`, `imvlInt_norm_taylor_remainder`), symmetric moments, moment-matching weight uniqueness (`node_avg_weights_unique`, `node_diff_weights_unique`, `stag_diff_weights_unique`), degree-9 polynomial identities, leading-error $O(h^8) + O(h^9)$ expansions, quantitative order $s = 4, 6, 8$ remainder bounds, and `HOS1`–`HOS4` operator bounds.
- [`Papers/arxiv_2507_06551/DirichletAndExamples.lean`](Papers/arxiv_2507_06551/DirichletAndExamples.lean): Boundary-modified `HOS1-D` and `HOS2-D` schemes (`IsHos1dSolution`, `IsHos2dSolution`) and $O(h^4)$ boundary/interior consistency bounds, Crank–Nicolson scheme and mass conservation (`IsCrankNicolsonSolution`, `crankNicolson_mass_conservation`), isotherm `(H1)`/`(H4)` proofs, regularized Freundlich isotherm (`phiEps`), error norms (`errL2`, `errLInf`, `massError`), and Section 5 Examples 1–6 setups and identities.
- [`Papers/arxiv_2507_06551/DiscreteOperators.lean`](Papers/arxiv_2507_06551/DiscreteOperators.lean): Periodic operator algebra and commutativity, Lemma 4.1, inverse operator `avgInvOp` and Lemma 4.3, Theorem 4.1 (`mass_conservation`), 4-equation/2-equation equivalence (`firstOrder_iff_reduced`, `exists_firstOrder_iff_reduced`), Lemma 4.2 (`gridInner_stagDiffCellToNodeOp`), Lemma 4.4 (`gridNormSq_nodeDiffOp_le`), Lemma 4.5 (`upsilon` inequalities), and the discrete Fourier comparison theorem (`gridNormSq_nodeDiffOp_mul_le`) via `PaperLib.Analysis.Fourier.CyclicPlancherel`.
- [`Papers/arxiv_2507_06551/StabilityAndConvergence.lean`](Papers/arxiv_2507_06551/StabilityAndConvergence.lean): Continuous/discrete periodic grid bridges, discrete summation by parts in Section 4.3 (`two_sum_gridInner_div_sum`), Theorem 4.2 (`periodic_stability_sharp`, `periodic_stability`, `periodic_stability_succ`) via `PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall`, truncation residuals (`periodicResidual1`, `periodicResidual2`), and `periodic_truncation_R1_R2_of_op_bounds` using `TauCeti.abs_sub_taylorWithinEval_le`.
- [`Papers/arxiv_2507_06551/Convergence.lean`](Papers/arxiv_2507_06551/Convergence.lean): Uniform-in-$h$, uniform-in-$\Delta t$ discrete residual-to-error estimates `periodic_convergence_of_residuals` and `periodic_convergence_of_residuals_succ` (Theorem 4.3).
- [`Papers/arxiv_2507_06551/SmoothConvergence.lean`](Papers/arxiv_2507_06551/SmoothConvergence.lean): Order-$s$ smooth PDE convergence theorems (`periodic_convergence_of_op_bounds`, `periodic_convergence_of_op_bounds_succ`) with compactness-derived bounds on $[0, x_R] \times [0, T]$, plus `periodic_convergence_s4`, `periodic_convergence_s6`, `periodic_convergence_s8`, and `hos1_convergence`–`hos4_convergence`.
- [`Papers/arxiv_2507_06551/DiscreteExistenceAndExamples.lean`](Papers/arxiv_2507_06551/DiscreteExistenceAndExamples.lean): Unconditional global discrete solvability (`exists_periodicSchemeStep`, `exists_periodicSchemeSolution`) via coercive energy minimization, plus joint non-vacuity and admissibility witnesses on Example 1 (`ex1_stability_admissible`, `ex1_convergence_admissible`).
- [`Papers/arxiv_2507_06551/ErrataCounterexamples.lean`](Papers/arxiv_2507_06551/ErrataCounterexamples.lean): Explicit standard-Lean-axiom counterexamples for all five discrepancies (`erratum1_lemma41_unabsoluted_Ra`, `erratum2_*`, `erratum3_hos4_parameter_swap`, `erratum4_*`, `erratum5_hos2d_left_boundary_index`).

## Source Correspondence Summary

| Manuscript Item (`Manuscript.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (`241-296`): Model, isotherms, Eqs. (1)–(4), `(H1)`–`(H4)` | `linearIsotherm`, `langmuirIsothermSigned`, `freundlichIsothermSigned`, `adsorptionTerm`, `IsModelH1`–`IsModelH4`, `*_isModelH1`, `*_isModelH4` |
| Section 3.1 Lemma 3.1 (`359-376`) | `imvlInt_taylor_remainder`, `imvlInt_norm_taylor_remainder` |
| Section 3.2 (`383-603`) & Appendix A (`1464-1493`): IMVL moments, weights, Eqs. (10) & (12), `HOS1`–`HOS4` | `node_avg_weights_unique`, `node_diff_weights_unique`, `stag_diff_weights_unique`, `contAvgOp_sub_contNodeDiffOp_expansion`, `contAvgOp_sub_contStagDiffOp_expansion`, `hos1`–`hos4_*_bound` |
| Section 3.3.1 (`606-705`): Periodic scheme Eqs. (23)–(24) | `IsPeriodicSchemeSolution`, `IsPeriodicFirstOrderSolution`, `firstOrder_iff_reduced`, `exists_periodicSchemeSolution` |
| Section 3.3.2 (`706-816`): `HOS1-D`, `HOS2-D`, norms $S_c$, $S_z$ | `hos1dL`, `hos1dK`, `hos2dG`, `IsHos1dSolution`, `IsHos2dSolution`, `hos1d*_bound`, `hos2d*_bound`, `gridInner`, `gridNormSq` |
| Section 4.1 Theorem 4.1 (`821-865`, Eq. (26)) | `mass_conservation_step`, `mass_conservation` |
| Section 4.2 Lemma 4.1 (`868-896`) | `coercivityRadius_mul_gridNormSq_le_gridInner_avgOp`, `gridInner_avgOp_le_upperRadius_mul_gridNormSq`, `coercivityRadius_sq_mul_gridNormSq_le_gridNormSq_avgOp`, `gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq` |
| Section 4.2 Lemma 4.2 (`897-915`) | `gridInner_stagDiffCellToNodeOp` |
| Section 4.2 Lemma 4.3 (`916-926`) | `avgInvOp`, `avgInvOp_comm`, `avgInvOp_symm`, `gridInner_avgInvOp_pos`, `le_gridNormSq_avgInvOp`, `gridNormSq_avgInvOp_le` |
| Section 4.2 Lemma 4.4 (`927-943`) | `gridNormSq_nodeDiffOp_le` |
| Section 4.2 Lemma 4.5 (`944-950`, Eq. (33)) | `upsilon`, `upsilon_sub_eq`, `half_sq_le_upsilon`, `upsilon_le_psiFn_mul`, `psiFn_mul_le_psiFn_sq`, `upsilon_sub_le_psiFn_sub_mul` |
| Section 4.2 Theorem 4.2 (`951-1049`) | `periodic_stability_sharp`, `periodic_stability`, `periodic_stability_succ`, `ex1_stability_admissible` |
| Section 4.3 Discrete summation by parts & Theorem 4.3 (`1050-1129`) | `two_sum_gridInner_div_sum`, `periodic_truncation_R1_R2_of_op_bounds`, `periodic_convergence_of_residuals`, `periodic_convergence_of_residuals_succ`, `periodic_convergence_of_op_bounds`, `periodic_convergence_of_op_bounds_succ`, `periodic_convergence_s4`, `periodic_convergence_s6`, `periodic_convergence_s8`, `hos1_convergence`–`hos4_convergence`, `ex1_convergence_admissible` |
| Section 5 (`1130-1444`): Crank–Nicolson, regularized Freundlich, Examples 1–6 | `IsCrankNicolsonSolution`, `crankNicolson_mass_conservation`, `phiEps`, `phiEps_sub_rpow_bounds`, `errL2`, `errLInf`, `massError_eq_zero`, `ex1*`–`ex6*` |

## Formalization Notes

This section records statement discrepancies and index/sign notes encountered when formalizing He Liu, Xiongbo Zheng, Xiaole Li, and Mingze Ji, *"A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption via Integral Method with Variational Limit"* (`arXiv:2507.06551v1`, `2025-07-09`), against `Manuscript.tex`. Every discrepancy is substantiated by a compiling counterexample theorem proved under standard Lean axioms in [`Papers/arxiv_2507_06551/ErrataCounterexamples.lean`](Papers/arxiv_2507_06551/ErrataCounterexamples.lean) and repaired in the main formalization.

---

### 1. Missing Absolute Values in Lemma 4.1 (`Manuscript.tex:869`)

- **Compiled source**: Section 4 (`Manuscript.tex:818`) restricts analysis to schemes satisfying $a_0 - 2|a_1| - 2|a_2| > 0$, whereas Lemma 4.1 (`Manuscript.tex:869`) defines $R_a \coloneqq a_0 - 2 a_1 - 2 a_2$ without absolute values and states $R_a \lVert C \rVert^2 \le \langle \mathcal{A} C, C \rangle$ and $R_a^2 \lVert C \rVert^2 \le \langle \mathcal{A} C, \mathcal{A} C \rangle$.
- **Discrepancy**: When $a_1 < 0$ or $a_2 < 0$, $a_0 - 2a_1 - 2a_2$ can exceed $a_0 + 2a_1 + 2a_2 = 1$, making the lower bound fail even on constant grid functions ($C \equiv 1$, where $\mathcal{A} C = C$).
- **Counterexample (`Papers.arxiv_2507_06551.erratum1_lemma41_unabsoluted_Ra`)**: With $m = 0$, $a_2 = 1/10$ (so $a_1 = -2/5$, $a_0 = 8/5$), $J = 5$, $h = 1$, and $C \equiv 1$, the standing criterion $a_0 - 2|a_1| - 2|a_2| = 3/5 > 0$ holds, while literal $R_a = 11/5$ and $\langle \mathcal{A} C, C \rangle = 5 < 11 = R_a \lVert C \rVert^2$.
- **Repair**: `coercivityRadius m a2` in [`Papers/arxiv_2507_06551/Defs.lean`](Papers/arxiv_2507_06551/Defs.lean) is defined with absolute values $a_0 - 2|a_1| - 2|a_2|$, under which all bounds of Lemma 4.1 (`DiscreteOperators.lean`) and Lemma 4.3 (`avgInvOp`) hold unconditionally.

---

### 2. Leading $h^8$ Terms and Appendix A Expansions (`Manuscript.tex:473, 547, 1478, 1490`)

- **Compiled source**:
  - Eq. (10) (`Manuscript.tex:473`) and Eq. (12) (`Manuscript.tex:547`) display the $h^8$ residual coefficient as $\frac{3024 a_2 + m^2}{241920} w_i^{(9)} h^8$ (and $\frac{3024 a_2^* + (m^*)^2}{241920}$ in Eq. (12)).
  - Appendix A expands $\mathcal{H}(m) w_i$ (`Manuscript.tex:1478`) and $\delta(m) w_i$ (`Manuscript.tex:1490`) with a spurious extra factor of $h$ on every term (writing e.g. $(2 d_1 + 4 d_2) w_i^{(1)} h$, and $h^7 (\dots) w_i^{(7)} h^7$ in the $\delta(m) w_i$ expansion), and the $\delta(m) w_i$ expansion writes the $h^3$ coefficient as $(\frac{9}{8} b_2 + \frac{1}{24})$ instead of $(\frac{1}{24} b_1 + \frac{9}{8} b_2)$.
- **Counterexamples**:
  - `Papers.arxiv_2507_06551.erratum2_eq_opp_h8`: For $w(x) = x^9 / 9!$, $v = w'$, $m = 0$, $a_2 = 0$, $h = 1$, $x = 0$, we have $w^{(5)}(0) = w^{(7)}(0) = 0$ and $w^{(9)}(0) = 1$, yet $\mathcal{A}(0,0) v(0) - \mathcal{H}(0) w(0) = 1/4320 \ne 0$.
  - `Papers.arxiv_2507_06551.erratum2_eq_op_h8`: On the same $w, v, m, a_2, h, x$, $\mathcal{A}(0,0) v(0) - \delta(0) w(0) = 13/1474560 \ne 0$.
  - `Papers.arxiv_2507_06551.erratum2_appA2_spurious_h`: For $w(x) = x$, $m = 0$, $h = 2$, $x = 0$, $\mathcal{H}(0) w(0) = 1 \ne 2$.
  - `Papers.arxiv_2507_06551.erratum2_appB1_spurious_h_and_missing_b1`: For $w(x) = x^3/6$, $m = 0$, $h = 2$, $x = 0$, $\delta(0) w(0) = 0 \ne -1/24$.
- **Repair**: [`Papers/arxiv_2507_06551/VariationalLimit.lean`](Papers/arxiv_2507_06551/VariationalLimit.lean) proves the exact polynomial identities `contAvgOp_poly8`, `contNodeDiffOp_poly9`, `contStagDiffOp_poly9` and the corrected Taylor expansions `contAvgOp_sub_contNodeDiffOp_expansion`, `contAvgOp_sub_contStagDiffOp_expansion`.

---

### 3. HOS4 Parameter Swap in Section 5 (`Manuscript.tex:1231-1232` vs `587-592`)

- **Compiled source**: Section 3.2 (`Manuscript.tex:587-592`) defines `HOS4` using $(9\sqrt{3/119}, 183/76160)$ in $(\mathcal{A}, \delta)$ and $(2\sqrt{6/7}, 1/70)$ in $(\mathcal{A}^*, \mathcal{H})$. In Section 5 (`Manuscript.tex:1231-1232`, repeated at `1250`), the text states $a_2^* = (m^*)^2/72 - 1/30$, $a_2 = m^2/288 - 3/640$ and says the error attains a minimum at $m^* = 9\sqrt{3/119}$, $m = 2\sqrt{6/7}$ (swapping $m$ and $m^*$).
- **Counterexample (`Papers.arxiv_2507_06551.erratum3_hos4_parameter_swap`)**: Under the unswapped pairing `(hos4NodeM, hos4NodeA2)` and `(hos4StagM, hos4StagA2)`, both the $h^4$ and $h^6$ error coefficients vanish identically; under the swapped Section 5 pairing, the $h^6$ coefficients remain nonzero ($-11/17136$ and $11/32256$).
- **Repair**: [`Papers/arxiv_2507_06551/Defs.lean`](Papers/arxiv_2507_06551/Defs.lean), [`Papers/arxiv_2507_06551/VariationalLimit.lean`](Papers/arxiv_2507_06551/VariationalLimit.lean) (`hos4_nodeDiff_bound`, `hos4_stagDiff_bound`), and [`Papers/arxiv_2507_06551/SmoothConvergence.lean`](Papers/arxiv_2507_06551/SmoothConvergence.lean) (`hos4_convergence`) use the unswapped `HOS4` parameters.

---

### 4. Uniform-in-$h$ Stability and Convergence Conditions (`Manuscript.tex:951-1129`)

- **Compiled source & proof gaps**:
  1. **Missing upper parameter bound ($m^2 < 7/2$)**: Theorem 4.2 (`Manuscript.tex:951-956`) and Theorem 4.3 (`Manuscript.tex:1063-1068`) assume only $R_a > 0$, `(H3)`, and `(H4)`, without constraining $m$.
  2. **Omitted Eq. (24) at $n = 0$ in the proof**: In Eq. (37) (`Manuscript.tex:974`), the stability proof uses Eq. (24) at $n$ and $n+1$, whereas Theorem 4.2 (`Manuscript.tex:952`) states $C, Z$ satisfy Eqs. (23)–(24); if Eq. (24) is omitted at $n = 0$, an arbitrary initial flux $Z^0 = 0$ fails the discrete compatibility condition.
  3. **Sign-sensitive $L_u := \max(u)$ (`Manuscript.tex:985`)**: Bounding $\lVert \mathcal{H}(u C) \rVert^2$ with $L_u := \max(u)$ ignores negative velocity values.
  4. **Unclosed $O(h^{-2})$ and $O(\Delta t^{-1})$ factors**: Eqs. (39), (41), and (50) (`Manuscript.tex:987, 995, 1038`) and the advection-term bound in the proof of Theorem 4.3 (`Manuscript.tex:1110`) bound $\mathcal{H}(u C)$ via Lemma 4.4, leaving an explicit $h^{-2}$ factor in the Gronwall coefficient (so the Gronwall constant blows up as $h \to 0$ unless $\Delta t \lesssim h^2$ or an $h$-independent bound is used); Eq. (41) (`Manuscript.tex:994`) also has a minor typo writing $C^{n+1}$ instead of $\partial_t C^{n+1}$, while the concluding convergence inequality in the proof of Theorem 4.3 omits $\Delta t$ from the $\beta^N$ term relative to `Manuscript.tex:1110`.
- **Counterexamples**:
  - `Papers.arxiv_2507_06551.erratum4_stability_blowup_without_m_bound`: At $m = m^* = 3/\sqrt{2}$, $a_2 = a_2^* = 3/32$ (where $R_a = 5/8 > 0$), $u \equiv D \equiv 1$, $\phi \equiv f \equiv 0$, for every $\tau_0, K > 0$ there is a grid $J = 3k$ with $h = \Delta t = 1/(3k) \le \tau_0$ and a period-3 mode satisfying Eqs. (23)–(24) for which $\lVert C^k \rVert^2 = (637/529)^k \lVert C^0 \rVert^2 > K \lVert C^0 \rVert^2$.
  - `Papers.arxiv_2507_06551.erratum4_missing_eq_dis2_at_zero`: For `HOS1` at $J = 2$, $u = 0$, $D = 1$, $\phi = f = 0$, $C^0 = (1, -1)$, $Z^0 = 0$, $\Delta t = h^2$, solving Eq. (23) at $n = 0$ and Eq. (24) at $n = 1$ forces $\lVert Z^1 \rVert^2 = \frac{3600}{28561 h^2} \lVert C^0 \rVert^2$.
  - `Papers.arxiv_2507_06551.erratum4_Lu_max_u_sign`: For $u(x) = \cos(2\pi x) - 2 \le -1$, on $J = 4$ with `HOS2` and $g = (0, 0, 1, 0)$, $\lVert \mathcal{H}(u g) \rVert^2 = \frac{9}{2 h^2} \lVert g \rVert^2 > \frac{(-1)^2 R_d}{h^2} \lVert g \rVert^2$.
- **Repair**: [`Papers/arxiv_2507_06551/DiscreteOperators.lean`](Papers/arxiv_2507_06551/DiscreteOperators.lean) establishes the discrete Fourier comparison `gridNormSq_nodeDiffOp_mul_le` whenever $m^2 < 7/2$ and $u \in C^1$ is periodic (using $L_u = \max |u|$ and $L_{u'} = \max |u'|$). Requiring `PeriodicSchemeEq2` for all $0 \le k \le N$ (`IsPeriodicSchemeSolution`), [`Papers/arxiv_2507_06551/StabilityAndConvergence.lean`](Papers/arxiv_2507_06551/StabilityAndConvergence.lean) (`periodic_stability`, `periodic_stability_sharp`, `periodic_stability_succ`) and [`Papers/arxiv_2507_06551/Convergence.lean`](Papers/arxiv_2507_06551/Convergence.lean) / [`Papers/arxiv_2507_06551/SmoothConvergence.lean`](Papers/arxiv_2507_06551/SmoothConvergence.lean) (`periodic_convergence_of_residuals`, `periodic_convergence_of_op_bounds`, `hos1`–`hos4_convergence`) close both stability and convergence uniformly in $h$ and $\Delta t$ via `ImplicitGronwall` (multiplying the error equation by $\Delta t$ before summing in time). All four schemes `HOS1`–`HOS4` satisfy $m^2 < 7/2$ (`hos1M_sq_lt`..`hos4StagM_sq_lt`).

---

### 5. Dirichlet `HOS2-D` Left-Boundary Index (`Manuscript.tex:795`)

- **Compiled source**: In Section 3.3.2(b) (`Manuscript.tex:793-797`), $\hat{\delta} w_{i+\lambda}$ defines the interior case for $i = 1, 2, \dots, J - 2$ and the left boundary case for $i = 0$ as
  $$\frac{1}{8h}\bigl(-10 w_{\frac{1}{2}-\lambda} + 15 w_{\frac{3}{2}-\lambda} - 9 w_{\frac{5}{2}-\lambda} + 5 w_{\frac{7}{2}-\lambda} - w_{\frac{9}{2}-\lambda}\bigr).$$
- **Discrepancy**: For $\lambda = 1/2$ (node-to-cell staggered derivative $C$), $i = 0$ evaluates at $x_{1/2}$ using nodes $w_0, \dots, w_4$, matching $w'(x_{1/2}) + O(h^4)$. However, for $\lambda = 0$ (cell-to-node staggered derivative $Z$), $i = 0$ uses cell centers $1/2, 3/2, 5/2, 7/2, 9/2$, whose coefficients match the derivative at $x_1 = h$ ($i = 1$) rather than $x_0 = 0$ ($i = 0$), while the `HOS2-D` scheme (`Manuscript.tex:802`) evaluates $\hat{\delta} Z_i$ on $i = 1, \dots, J - 1$ (where the interior 4-point stencil would also require an out-of-bounds cell $Z_{-1/2}$ at $i = 1$).
- **Counterexample (`Papers.arxiv_2507_06551.erratum5_hos2d_left_boundary_index`)**: On $w(x) = x^2 / 2$ and $h = 1/6$ ($J = 6$), the literal $\lambda = 0$ formula at `Manuscript.tex:795` evaluates to $1/6 = w'(x_1) \ne 0 = w'(x_0)$ (error $h$ against $w'(x_0)$, and difference $1/12 = h/2$ against $\hat{\mathcal{A}}(w')_0$).
- **Repair**: [`Papers/arxiv_2507_06551/DirichletAndExamples.lean`](Papers/arxiv_2507_06551/DirichletAndExamples.lean) defines `hos2dStagDiffCellToNodeHat` (for $J \ge 5$) with this stencil at $i = 1$ (matching `hos2dNodeAvg` of $w'$ at $i = 1$ to $O(h^4)$, proved in `hos2dNodeAvg_sub_hos2dStagDiffCellToNodeHat_bound`) and interior cells $2 \le i \le J - 2$.

---

### 6. Additional Notation and Indexing Notes

- **Dirichlet flux sign (`Manuscript.tex:711`)**: Prints $c_x = \frac{z}{D}$ instead of $c_x = -\frac{z}{D}$ (cf. $z = -D c_x$ in `Manuscript.tex:615, 620` and the discrete equation `Manuscript.tex:764`). The formalization uses $-z/D$ consistently.
- **Theorem 4.2 and Theorem 4.3 summation limits (`Manuscript.tex:954, 1046, 1066`)**: Theorem 4.2 writes $\sum_{n=0}^N \Delta t \lVert f^n \rVert^2$ in the statement (`954`), $\sum_{n=0}^N \Delta t \lVert f^{n+1} \rVert^2$ in the concluding line (`1046`), and sums $0 \le n \le N - 1$ in the body of the proof (`978, 1027`). All three forms (`periodic_stability`, `periodic_stability_succ`, and `periodic_stability_sharp`) are proved in [`Papers/arxiv_2507_06551/StabilityAndConvergence.lean`](Papers/arxiv_2507_06551/StabilityAndConvergence.lean). Similarly, Theorem 4.3 (`Manuscript.tex:1066`) sums $n = 0, \dots, N$ (covering $N + 1$ steps up to $(N+1)\Delta t \le T$); both the $N$-step (`Finset.range N`) and literal $(N+1)$-step (`Finset.range (N + 1)`) statements (`*_succ`) are proved in [`Papers/arxiv_2507_06551/Convergence.lean`](Papers/arxiv_2507_06551/Convergence.lean) and [`Papers/arxiv_2507_06551/SmoothConvergence.lean`](Papers/arxiv_2507_06551/SmoothConvergence.lean).
- **Minor typographical notes**: `Manuscript.tex:570` writes $v_{+\lambda}$ for $v_{i+\lambda}$; `Manuscript.tex:1226` writes `HSO4` for `HOS4`.
