# Formalization of `arXiv:2501.17138v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Giovani Peruzzo, *"Useful Trick to Compute Correlation Functions of Composite Operators"* (`arXiv:2501.17138v3`).

## Formalization Notes

This document records five minor mathematical discrepancies identified in Giovani Peruzzo, *"Useful Trick to Compute Correlation Functions of Composite Operators"* (`arXiv:2501.17138v3`), together with formalized counterexamples and adjusted formulations in `Papers/arxiv_2501_17138/`.

---

### 1. Sign of the On-Shell Equation of Motion for $B(x)$
- **Location**: `article_composite_operators_trick_v3.tex`, Section 3, Eq. (8) (following Eq. (7)).
- **Compiled statement**:
  $$\frac{\delta S_{B}}{\delta B}=B-\alpha \frac{1}{n!}\phi^n=0 \Leftrightarrow\ B=-\alpha \frac{1}{n!}\phi^n.$$
- **Note**: For $S_B = S + \int d^d x \left(\frac{B^2}{2} - \alpha \frac{1}{n!} B \phi^n\right)$ (Eq. (6)), setting $\frac{\delta S_B}{\delta B(x)} = B(x) - \alpha O(x) = 0$ yields $B(x) = +\alpha O(x)$ rather than $-\alpha O(x)$. Note that Eq. (24) in Appendix A and the Gaussian collapse Eq. (16) use the consistent positive sign.
- **Formalized counterexample & repair** ([`AnalyticEuclidean.lean`](Papers/arxiv_2501_17138/AnalyticEuclidean.lean), [`ContinuumEuclidean.lean`](Papers/arxiv_2501_17138/ContinuumEuclidean.lean)):
  - Counterexamples: `Papers.arxiv_2501_17138.errata_eom_sign_counterexample` (finite lattice) and `Papers.arxiv_2501_17138.continuum_sign_erratum_counterexample` (continuum $\mathbb{R}^d$)
  - Repairs: `Papers.arxiv_2501_17138.deriv_actionB_update_eq_zero_iff`, `Papers.arxiv_2501_17138.sourcedActionB_classical_ward`, `Papers.arxiv_2501_17138.continuum_eom_B_iff`, and `Papers.arxiv_2501_17138.continuum_classical_ward_identity`

---

### 2. Denominator of the Auxiliary-Field Correlation Function $\langle B(x_1)\ldots B(x_r)\rangle^{S_B}$
- **Location**: `article_composite_operators_trick_v3.tex`, Section 3, Eq. (9).
- **Compiled statement**:
  $$\left\langle B\left(x_{1}\right)\ldots B\left(x_{r}\right)\right\rangle ^{S_{B}}=\frac{\int D\phi DB\,B\left(x_{1}\right)\ldots B\left(x_{r}\right)e^{-S_{B}}}{\int DB\,e^{-S_{B}}}.$$
- **Note**: The denominator omits the $\int D\phi$ functional integration over $\phi$, leaving $\int DB\, e^{-S_B[\phi, B]} = \sqrt{2\pi}^{|V|} \exp\!\left(-S[\phi] + \frac{\alpha^2}{2}\int O(\phi)^2\right)$ dependent on the unintegrated field configuration $\phi$ whenever $\alpha \neq 0$ or $S[\phi] \neq 0$, and giving an unnormalized $0$-point function $\langle 1 \rangle^{S_B} \neq 1$.
- **Formalized counterexample & repair** ([`AnalyticEuclidean.lean`](Papers/arxiv_2501_17138/AnalyticEuclidean.lean)):
  - Counterexample: `Papers.arxiv_2501_17138.errata_partitionB_normalization_counterexample`
  - Repair: `Papers.arxiv_2501_17138.partitionB_eq`, `Papers.arxiv_2501_17138.ZB_anal_apply`, and `Papers.arxiv_2501_17138.Z'B_anal_eq` (normalizing by $Z_B[\alpha] = \int D\phi DB\, e^{-S_B}$)

---

### 3. Symmetry Factor of the Two-Loop Tadpole-on-Bubble Diagram in Eq. (14) (Line 2)
- **Location**: `article_composite_operators_trick_v3.tex`, Section 4, Eq. (14), second line of $\langle O(p)O(-p)\rangle_c^S$ (corresponding to the bottom-left diagram of Figure 4).
- **Compiled statement**: The tadpole-on-bubble term is written with prefactor $-\frac{\lambda}{4}$:
  $$-\frac{\lambda}{4}\int\frac{d^{d}k}{\left(2\pi\right)^{d}}\Delta_{\phi\phi}\left(k\right)^{2}\Delta_{\phi\phi}\left(k-p\right)\int\frac{d^{d}l}{\left(2\pi\right)^{d}}\Delta_{\phi\phi}\left(l\right).$$
- **Note**: In the perturbative expansion of $\langle \frac{\phi^2(x)}{2} \frac{\phi^2(y)}{2} \left(-\frac{\lambda}{4!}\int d^d z\,\phi^4(z)\right)\rangle_c$, the combinatorial denominator is $2!\cdot 2!\cdot 4! = 96$. Choosing which leg of the first $O$-vertex contracts directly with the second $O$-vertex ($2$ ways), which leg of the second $O$-vertex pairs with it ($2$ ways), and which $2$ ordered legs of the $\phi^4$-vertex attach to the $2$ remaining $O$-legs ($4 \times 3 = 12$ ways; the remaining $2$ legs of $\phi^4$ form the tadpole uniquely) yields $2 \times 2 \times 12 = 48$ Wick contractions (symmetry factor $S = 96/48 = 2$). The prefactor is therefore $-\lambda \cdot \frac{48}{96} = -\frac{\lambda}{2}$, not $-\frac{\lambda}{4}$ (which corresponds to symmetry factor $4$).
- **Formalized counterexample & repair** ([`Phi4WickCounts.lean`](Papers/arxiv_2501_17138/Phi4WickCounts.lean), [`Phi4ErrataIntegrals.lean`](Papers/arxiv_2501_17138/Phi4ErrataIntegrals.lean)):
  - Exact Wick pairing count (`48`) and prefactor (`-lam / 2`): `Papers.arxiv_2501_17138.card_filter_isTadpoleOnBubble1` and `Papers.arxiv_2501_17138.coeff_tadpoleOnBubble1`
  - 1D Euclidean counterexample (`-3/128` vs. `-3/64` at $d=1, m=1, \lambda=1, p=0$): `Papers.arxiv_2501_17138.errata_tadpole_coeff_counterexample`
  - Repaired term: `Papers.arxiv_2501_17138.tadpoleRepairedTerm`

---

### 4. Three-Loop Momentum Integral and Omitted Chain Topology in Eq. (14) (Line 3)
- **Location**: `article_composite_operators_trick_v3.tex`, Section 4, Eq. (14), third line of $\langle O(p)O(-p)\rangle_c^S$ (corresponding to the bottom-right diagram of Figure 4).
- **Compiled statement**:
  $$+\frac{\lambda^2}{8}\int\frac{d^{d}k}{\left(2\pi\right)^{d}}\Delta_{\phi\phi}\left(k\right)\Delta_{\phi\phi}\left(p-k\right)\int\frac{d^{d}l}{\left(2\pi\right)^{d}}\Delta_{\phi\phi}\left(l\right)\Delta_{\phi\phi}\left(k-l\right)\int\frac{d^{d}q}{\left(2\pi\right)^{d}}\Delta_{\phi\phi}\left(q\right)\Delta_{\phi\phi}\left(p-q\right).$$
- **Note**:
  1. For the overlapping/crossed two-$\phi^4$-vertex diagram depicted in the bottom-right of Figure 4 (where each $O$-vertex connects by one $\phi$-line to each of the two $\phi^4$-vertices and the two $\phi^4$-vertices are joined by two internal $\phi$-lines), momentum conservation at the vertices couples the three loop momenta $(k, q, l)$ through the shared propagator $\Delta_{\phi\phi}(k - q - l)$ rather than factoring into a product of a 2-loop sunset-insertion integral and an independent 1-loop bubble integral $\int_q \Delta(q)\Delta(p-q)$. Moreover, the combinatorial denominator is $2!\cdot 2!\cdot 2!\cdot (4!)^2 = 4608$, and the number of Wick contractions is $2 \times 2 \times (4 \times 3)^2 \times 2 = 1152$, giving prefactor $+\lambda^2 \cdot \frac{1152}{4608} = +\frac{\lambda^2}{4}$ (symmetry factor $4$) rather than $+\frac{\lambda^2}{8}$.
  2. At the same order $O(\lambda^2)$ with no tadpoles, there is also a second connected two-$\phi^4$-vertex topology—the three-bubble chain (iterated $s$-channel bubble chain)—which has $2 \times (4 \times 3)^2 \times 2 = 576$ Wick contractions, prefactor $+\lambda^2 \cdot \frac{576}{4608} = +\frac{\lambda^2}{8}$ (symmetry factor $8$), and momentum integral $\left(\int \frac{d^d k}{(2\pi)^d} \Delta_{\phi\phi}(k)\Delta_{\phi\phi}(p-k)\right)^3$.
- **Formalized counterexample & repair** ([`Phi4WickCounts.lean`](Papers/arxiv_2501_17138/Phi4WickCounts.lean), [`Phi4ErrataIntegrals.lean`](Papers/arxiv_2501_17138/Phi4ErrataIntegrals.lean)):
  - Exact Wick pairing counts and prefactors (`1152` giving `lam^2 / 4`, and `576` giving `lam^2 / 8`): `Papers.arxiv_2501_17138.card_filter_isFig4Cross2`, `Papers.arxiv_2501_17138.coeff_fig4Cross2`, `Papers.arxiv_2501_17138.card_filter_isThreeBubbleChain2`, `Papers.arxiv_2501_17138.coeff_threeBubbleChain2`
  - 1D Euclidean counterexample at $d=1, m=1, \lambda=1, p=0$ (Eq. (14) line 3 evaluates to `1/576`, three-bubble chain evaluates to `1/512`, and coupled Fig. 4 diagram satisfies `9/4096 ≤ threeLoopFig4Term 1 1 1 0`): `Papers.arxiv_2501_17138.errata_threeLoop_integral_counterexample`
  - Repaired partial sum of the Figure 4 diagrams plus the three-bubble chain (note that the $O(\lambda^2)$ terms are three-loop rather than two-loop, and the tadpole-free sunset-on-bubble diagram and $O(\lambda^2)$ tadpole diagrams are not included): `Papers.arxiv_2501_17138.twoPointRepairedThroughTwoLoop`

---

### 5. Dimensional Renormalizability Condition for $\phi^{2n}$ in Arbitrary Dimension $d$
- **Location**: `article_composite_operators_trick_v3.tex`, Section 5 (prose preceding Eq. (17)).
- **Compiled statement**:
  > *"...if $n>\frac{d}{2}$ we have to deal with a non-renormalizable theory defined by $S_B$."*
- **Note**: In $d$ spacetime dimensions, a scalar field $\phi$ has engineering mass dimension $[\phi] = \frac{d - 2}{2}$, so a $\phi^{2n}$ interaction coupling has mass dimension $[g_{2n}] = d - 2n[\phi] = d - n(d - 2)$. Power-counting non-renormalizability ($[g_{2n}] < 0$) is therefore $n(d - 2) > d$, i.e., for $d > 2$,
  $$n > \frac{d}{d - 2}.$$
  The formula $n > \frac{d}{2}$ agrees with $n > \frac{d}{d - 2}$ in $d = 4$ (where both reduce to $n > 2$), but disagrees for $d \neq 4$: e.g. at $d = 6, n = 2$, $n \not> 6/2 = 3$ even though $[g_4] = 6 - 2(6 - 2) = -2 < 0$ (non-renormalizable $\phi^4$ in $6$D), whereas at $d = 3, n = 2$, $n > 3/2$ even though $[g_4] = 3 - 2(3 - 2) = +1 > 0$ (super-renormalizable $\phi^4$ in $3$D). Notice that Eq. (21) of the paper already uses the exact $d$-dependent power-counting formulas for all $d$.
- **Formalized counterexamples & repair** ([`PowerCounting.lean`](Papers/arxiv_2501_17138/PowerCounting.lean)):
  - Counterexamples: `Papers.arxiv_2501_17138.renormalizability_threshold_d6_n2_counterexample` and `Papers.arxiv_2501_17138.renormalizability_threshold_d3_n2_counterexample`
  - Sharp threshold equivalence: `Papers.arxiv_2501_17138.phi2nCouplingMassDim_lt_zero_iff_rat` and `Papers.arxiv_2501_17138.phi2nCouplingMassDim_four_lt_zero_iff`

## Source & Attribution

- **Title**: *Useful Trick to Compute Correlation Functions of Composite Operators*
- **Author(s)**: Giovani Peruzzo
- **Copyright**: Copyright © 2025 Giovani Peruzzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17138 (`arXiv:2501.17138v3`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical constructions, derivations, Feynman-rule computations, combinatorial Wick-pairing counts, functional Ward identities, both finite-lattice and continuum $\mathbb{R}^d$ Euclidean path-integral proofs (including the 1PI effective action $\Gamma'_B$ Legendre transform and Ward identity), QFT Wick-contraction derivations, and Feynman multigraph power-counting theorems in `arXiv:2501.17138v3` (Sections 2–5, Appendix A, and Figures 1–7) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with counterexamples and adjusted formulations for five minor source discrepancies documented in [Formalization Notes](#formalization-notes).

## Module Architecture & Correspondence

- Package directory: [`Papers/arxiv_2501_17138/`](Papers/arxiv_2501_17138/) (namespace `Papers.arxiv_2501_17138`).

| Module | Paper Sections / Equations / Figures | Key Declarations |
| --- | --- | --- |
| [`FormalSeriesInverse.lean`](Papers/arxiv_2501_17138/FormalSeriesInverse.lean) | App. A (Eq. (26) Legendre map inversion) | `mvPowerSeries_inverse_exists` |
| [`FunctionalWard.lean`](Papers/arxiv_2501_17138/FunctionalWard.lean) | Sec. 2 (Eqs. (1), (4)–(5)), Sec. 3 (Eq. (10)), App. A (Eqs. (22)–(32)), Figs. 1–2 (perturbative / finite lattice) | `SourceVar`, `SatisfiesWardIdentity`, `SatisfiesGammaWardIdentity`, `exists_pertGamma'B_of_vev_zero`, `phi4_exists_pertGamma'B`, `ward_one_point`, `ward_one_point_boundary`, `master_equation_descFactorial`, `master_equation_factorial`, `master_equation`, `coeff_connCorrB_series_eq_connCorrO`, `satisfiesWardIdentity_pertW'B`, `perturbative_master_equation`, `perturbative_master_equation_compositePower`, `connCorrO_phi4_two_point_constCoeff`, `connCorrO_phi4_two_point_ne_zero`, `connCorrB_phi4_two_point_coeff_two` |
| [`AnalyticEuclidean.lean`](Papers/arxiv_2501_17138/AnalyticEuclidean.lean) | Sec. 2 (Eqs. (4)–(5)), Sec. 3 (Eqs. (6), (8)–(10)), Sec. 4 (Eq. (16), Fig. 7), App. A (Eqs. (22)–(28)) (finite lattice) | `compositePowerOp`, `actionB`, `sourcedActionB`, `deriv_actionB_update_eq_zero_iff`, `sourcedActionB_classical_ward`, `errata_eom_sign_counterexample`, `ZAnal`, `WAnal`, `ZBAnal`, `WBAnal`, `Z'BAnal`, `W'BAnal`, `ZModAnal`, `WModAnal`, `errata_partitionB_normalization_counterexample`, `partitionB_eq`, `Z'B_anal_eq`, `W'B_anal_eq`, `ward_identity_W'B_anal_fderiv`, `ward_identity_W'B_anal`, `master_equation_from_ward_hyp`, `master_equation_from_ward`, `master_equation_from_gaussian`, `phi4_integrable_exp_moments`, `phi4_nonvacuity_master_equation`, `stdGaussianPi`, `integral_eval_mul_eval_stdGaussianPi`, `gaussian_collapse_phi2`, `gaussian_collapse_phi2_stdGaussian` |
| [`AnalyticEffectiveAction.lean`](Papers/arxiv_2501_17138/AnalyticEffectiveAction.lean) | App. A (Eqs. (25)–(27), (10)) (finite-lattice 1PI effective action `Γ'_B` & Legendre transform) | `gamma'BAnal`, `gamma'B_anal_eq_at_critical`, `gamma'B_anal_contDiffAt_and_ward`, `ward_identity_gamma'B_anal_fderiv`, `ward_identity_gamma'B_anal_iff_W'B_anal`, `master_equation_from_gamma'B`, `phi4_nonvacuity_gamma'B_ward` |
| [`ContinuumEuclidean.lean`](Papers/arxiv_2501_17138/ContinuumEuclidean.lean) | Secs. 2–4 & App. A (continuum `ℝ^d` functional integrals, Eqs. (3)–(10), (16), (22)–(28)) | `Rd`, `L2Rd`, `continuumCompositePowerOp`, `continuumActionB`, `continuumSourcedActionB`, `hasFDerivAt_continuumActionB`, `continuum_eom_B_iff`, `continuum_classical_ward_identity`, `continuum_sign_erratum_counterexample`, `l2RdBasis`, `whiteNoiseMeasure`, `whiteNoiseField`, `integral_whiteNoiseField_mul`, `integral_exp_whiteNoiseField`, `continuum_gaussian_collapse`, `continuumUnnormZ'B`, `continuumZ'B`, `continuumW'B`, `continuumW'B_eq`, `contDiffOn_continuumW'B`, `continuum_ward_identity_W'B_fderiv` |
| [`ContinuumEffectiveAction.lean`](Papers/arxiv_2501_17138/ContinuumEffectiveAction.lean) | Secs. 2–4 & App. A (continuum `ℝ^d` Master Equation, 1PI `Γ'_B`, Eqs. (10), (25)–(28)) | `continuum_master_equation_from_ward`, `continuum_master_equation_from_gaussian`, `continuumGamma'B`, `continuumGamma'B_eq_at_critical`, `continuumGamma'B_zero_eq_sSup_JB`, `continuumGamma'B_zero_contDiffAt_and_ward`, `continuum_ward_identity_gamma'B_zero_fderiv`, `continuum_ward_identity_gamma'B_zero_iff_W'B` |
| [`ContinuumPhi4Witness.lean`](Papers/arxiv_2501_17138/ContinuumPhi4Witness.lean) | Secs. 2–4 & App. A (continuum `ℝ^d` `λφ⁴` exponential moments & non-vacuity witnesses, Eqs. (10), (25)–(27)) | `continuumPhi4ModeAction`, `continuum_phi4_integrable_exp_moments`, `continuum_phi4_nonvacuity_master_equation`, `continuum_phi4_nonvacuity_gamma'B_critical`, `continuum_phi4_even`, `continuum_phi4_nonvacuity_gamma'B_ward` |
| [`WickMaster.lean`](Papers/arxiv_2501_17138/WickMaster.lean) | Sec. 3 (Eq. (10) Wick derivation, Figs. 1, 2, 5, 6) | `bPhiRel`, `IsConnectedBContraction`, `isConnectedBContraction_of_connected`, `isConnectedBContraction_iff_connected`, `not_isConnectedBContraction_of_lt`, `isEmpty_isConnectedBContraction_of_lt`, `card_isConnectedBContraction_two_zero`, `isConnectedBContractionPermEquiv`, `card_isConnectedBContraction_eq_factorial`, `card_filter_isConnectedBContraction_eq_factorial`, `bContractionWeight_eq_one`, `alphaExpansion`, `inv_factorial_mul_iteratedDeriv_alphaExpansion`, `master_equation_from_wick`, `integral_bField_mul_pow_sum_eq_isserlis`, `wickConnectedBCorr`, `wickConnectedBCorr_self`, `master_equation_from_wick_qft` |
| [`Phi4WickCounts.lean`](Papers/arxiv_2501_17138/Phi4WickCounts.lean) | Sec. 4 (Eq. (14), Fig. 4) | `Phi4Leg0`, `IsConnected0`, `card_filter_isConnected0`, `coeff_lambda0`, `Phi4Leg1`, `IsDoubleBubble1`, `card_filter_isDoubleBubble1`, `coeff_doubleBubble1`, `IsTadpoleOnBubble1`, `card_filter_isTadpoleOnBubble1`, `coeff_tadpoleOnBubble1`, `card_filter_isConnected1`, `Phi4Leg2`, `IsFig4Cross2`, `card_filter_isFig4Cross2`, `coeff_fig4Cross2`, `IsThreeBubbleChain2`, `card_filter_isThreeBubbleChain2`, `coeff_threeBubbleChain2` |
| [`Phi4ErrataIntegrals.lean`](Papers/arxiv_2501_17138/Phi4ErrataIntegrals.lean) | Sec. 3 (Eq. (7)), Sec. 4 (Eqs. (13)–(15), unnumbered $\Gamma_{B\phi\phi}$ Feynman rule, Figs. 3–6) | `phiPropagator`, `bPropagator`, `vertexPhi4`, `vertexBPhi2`, `loopNorm`, `alpha4_first_diagram_eq`, `bubbleIntegral`, `tadpoleBaseIntegral`, `tadpolePaperTerm`, `tadpoleRepairedTerm`, `threeLoopPaperTerm`, `threeLoopChainTerm`, `threeLoopFig4Term`, `twoPointRepairedThroughTwoLoop`, `errata_tadpole_coeff_counterexample`, `errata_threeLoop_integral_counterexample` |
| [`PowerCounting.lean`](Papers/arxiv_2501_17138/PowerCounting.lean) | Sec. 5 (Eqs. (17)–(21)) | `superficialDegree`, `CompositeDiagram`, `CompositeDiagram.vertexCounts_add_loopCount`, `CompositeDiagram.two_mul_internalPhiCount_add_externalPhiCount`, `CompositeDiagram.two_mul_superficialDegree_eq`, `CompositeDiagram.superficialDegree_four_eq`, `AuxiliaryDiagram`, `AuxiliaryDiagram.vertexCounts_add_loopCount`, `AuxiliaryDiagram.two_mul_internalPhiCount_add_externalPhiCount`, `AuxiliaryDiagram.two_mul_internalBCount_add_externalBCount`, `AuxiliaryDiagram.two_mul_superficialDegree_eq`, `AuxiliaryDiagram.toCompositeDiagram`, `AuxiliaryDiagram.allOrders_powerCounting_equivalence`, `connected_contractEdges`, `ncard_vertexSet_contractEdges_singleton`, `cyclomaticNumber_contractEdges_singleton`, `AuxiliaryDiagram.contractBEdge_invariance`, `phi2nCouplingMassDim_lt_zero_iff_rat`, `phi2nCouplingMassDim_four_lt_zero_iff`, `renormalizability_threshold_d6_n2_counterexample`, `renormalizability_threshold_d3_n2_counterexample`, `doubleBubbleAuxDiagram_invariants`, `doubleBubbleCompositeDiagram_invariants`, `alpha4TwoBubbleAuxDiagram_invariants` |

## Notes on Formalization Notes

Five minor typographical/combinatorial discrepancies in `arXiv:2501.17138v3` were identified and formally verified with explicit counterexamples and adjusted formulations; see [Formalization Notes](#formalization-notes) for exact source locations and formalized theorem names.
