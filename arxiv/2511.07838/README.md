# Formalization of *Derivation of resonance-based schemes via normal forms* (`arXiv:2511.07838`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Derivation of resonance-based schemes via normal forms*
- **Author(s)**: Yvain Bruned
- **Copyright**: Copyright © 2025 Yvain Bruned (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07838 (`arXiv:2511.07838v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2511.07838`
(*Derivation of resonance-based schemes via normal forms* by Yvain Bruned) proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside in
`namespace Papers.arxiv_2511_07838` and are exported by the umbrella module
[`Papers/arxiv_2511_07838.lean`](Papers/arxiv_2511_07838/).

Every compiled definition, assumption, proposition, theorem, corollary, and worked example of the
source preprint is formalized faithfully on canonical `Mathlib` types (`MvPolynomial`,
`AddMonoidAlgebra`, `TensorProduct`, `Multiset`, `MeasureTheory` interval integrals, and
topological infinite sums `tsum`). Where a printed formula in `arXiv:2511.07838` contains a
mathematical discrepancy, we prove both a compiling genuine-carrier counterexample to the printed
claim and the sharp repaired theorem; all such discrepancies are catalogued in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2511_07838.lean`](Papers/arxiv_2511_07838/) | Top-level umbrella re-exporting all 27 modules |
| [`PhasePolynomials.lean`](Papers/arxiv_2511_07838/PhasePolynomials.lean) | Symbolic frequencies `SymFreq`, phase polynomials `FreqPoly`, dispersion symbols, individual-frequency degree `freqDeg` and top slice `topFreqSlice` |
| [`AdaptiveSplitting.lean`](Papers/arxiv_2511_07838/AdaptiveSplitting.lean) | Dominant/lower projection `projDom`/`projLow`, word dominant/lower phases, regularity-adaptive splitting, cubic NLS corolla splitting example |
| [`ExpPoly.lean`](Papers/arxiv_2511_07838/ExpPoly.lean) | Exponential-polynomial algebra `ExpPoly`, evaluation, formal differentiation, truncation $\mathcal{P}_r$, and exponential Taylor remainder bounds |
| [`DecoratedTrees.lean`](Papers/arxiv_2511_07838/DecoratedTrees.lean) | Unordered Fourier-decorated trees `DecTree`, forests, symmetry factor $S(T)$, phase $\mathscr{F}(T)$, alternating trees |
| [`OscillatoryIntegrals.lean`](Papers/arxiv_2511_07838/OscillatoryIntegrals.lean) | Oscillatory integral map $\Pi$, root decomposition, Proposition 3.2, uniform bounds, cubic NLS tree examples |
| [`ElementaryDifferentials.lean`](Papers/arxiv_2511_07838/ElementaryDifferentials.lean) | Elementary differentials $\Upsilon(T)$, planar Duhamel shapes `PlanarShape`, NLS trees $T_0, \dots, T_3$ and $\Upsilon[T_3]$ counterexample |
| [`DuhamelTrees.lean`](Papers/arxiv_2511_07838/DuhamelTrees.lean) | Finite planar/unordered shape enumerations, exact orbit-stabilizer identity $\#\mathrm{Fiber}(T_0)\cdot S(T_0) = (n_+! n_-!)^{|T_0|_{\mathrm{ord}}}$, B-series `treeSeries` (Proposition 2.2) |
| [`DuhamelBounds.lean`](Papers/arxiv_2511_07838/DuhamelBounds.lean) | Fourier convolution `convProd`, `DispersiveSymmetry`, `IsDuhamelSolution`, `WeightedL1Bound`, parity-conjugation symmetry, weighted $\ell^1(\mathbb{Z}^d)$ bounds |
| [`DuhamelSeries.lean`](Papers/arxiv_2511_07838/DuhamelSeries.lean) | Time continuity of planar terms, weighted $\ell^1$ Lipschitz convolution bounds, Duhamel Picard recurrence `planarTermOrd_succ_eq_integral` |
| [`DuhamelError.lean`](Papers/arxiv_2511_07838/DuhamelError.lean) | Proposition 2.2 ($\ell^1$ and pointwise Fourier-mode bounds `tsum_norm_sub_treeSeries_le`, `norm_sub_treeSeries_le`) and spatially constant cubic NLS wave non-vacuity witness |
| [`ForestAlgebra.lean`](Papers/arxiv_2511_07838/ForestAlgebra.lean) | Forest algebra $\mathcal{H}$, Butcher–Connes–Kreimer coproduct $\Delta_{\mathrm{BCK}}$, grafting $\curvearrowright$, and adjoint $\curvearrowright^*$ |
| [`Arborification.lean`](Papers/arxiv_2511_07838/Arborification.lean) | Word algebra $T(A)$ with shuffle product, arborification map $\mathfrak{a}$, graded components $\mathfrak{a}_p$, shuffle-morphism theorem |
| [`CoproductCoassoc.lean`](Papers/arxiv_2511_07838/CoproductCoassoc.lean) | Proposition 3.1, counterexample to the printed $\curvearrowright^*$ typo, reduced coproduct $\tilde{\Delta}_{\mathrm{BCK}}$, and Proposition 5.6 |
| [`IntegrationByParts.lean`](Papers/arxiv_2511_07838/IntegrationByParts.lean) | Section 4 cubic NLS normal-form twisting, `ibpExpPoly`, repaired Proposition 4.1 (integration-by-parts identity), and two counterexamples |
| [`NormalFormCharacters.lean`](Papers/arxiv_2511_07838/NormalFormCharacters.lean) | Mould character $\tilde{\Psi}$ and shuffle morphism, normal-form characters $\Psi^{n,r}_{m,a}$ (Definition 5.4), closed-form trajectory sum, adaptive & non-adaptive variants |
| [`PartialDerivative.lean`](Papers/arxiv_2511_07838/PartialDerivative.lean) | Repaired Proposition 5.7 and remainder bound `norm_psiRem_le`, normal-form character example (for all $n < 6$), and counterexamples to printed typos |
| [`BilinearPairings.lean`](Papers/arxiv_2511_07838/BilinearPairings.lean) | Bilinear pairings on $\mathcal{H} \otimes T(A)$, time-interval `ExpPoly` bounds, structural support lemmas, and evaluated Proposition 3.1 pairing |
| [`NormalFormExpansion.lean`](Papers/arxiv_2511_07838/NormalFormExpansion.lean) | Proposition 5.8 (`taylor_phi`, `norm_taylorPhiStepRem_le`), Corollary 5.9, and reduced-coproduct typo counterexample |
| [`LowRegularityScheme.lean`](Papers/arxiv_2511_07838/LowRegularityScheme.lean) | Theorem 5.10: recursive approximation $\Pi^{n,r} T$, local error constant $E^{n,r}(T)$, tree/forest error bounds, and regularity-adaptive specialization |
| [`MainLowRegularityScheme.lean`](Papers/arxiv_2511_07838/MainLowRegularityScheme.lean) | General-splitting Corollary 5.11 (low-regularity scheme and local error estimate), physical-space local-error remark, and cubic NLS non-vacuity witnesses |
| [`TreeRenameEquivariance.lean`](Papers/arxiv_2511_07838/TreeRenameEquivariance.lean) | Frequency-map transport, index-bijection equivariance across $\Delta_{\mathrm{BCK}}$, $\curvearrowright^*$, $\mathfrak{a}$, $\Psi_{m,a}$, $\Pi^{n,r}$, $E^{n,r}$, and `dispEdgePhase` |
| [`AdaptiveLowRegularityScheme.lean`](Papers/arxiv_2511_07838/AdaptiveLowRegularityScheme.lean) | Symbolic-leaf regularity-adaptive scheme `adaptLowRegScheme` preserving independent leaf variables before `projDom`, `main_low_schemes_adaptive`, and `local_error_physical_adaptive` (supporting both $n_- = 0$ odd-order and $n_- > 0$ symmetric symbols) |
| [`AdaptiveSchemeWitnesses.lean`](Papers/arxiv_2511_07838/AdaptiveSchemeWitnesses.lean) | Nonzero-frequency 1D/2D cubic NLS corolla splitting checks, dispersive NLS plane-wave & constant-wave witnesses, and odd-order ($\sigma = 3, n_- = 0$) KdV / nonzero-mode witnesses for `adaptLowRegScheme` |
| [`DominantFormula.lean`](Papers/arxiv_2511_07838/DominantFormula.lean) | Tree-recursive dominant phase $\mathscr{F}_{\mathrm{dom}}(T)$ and sharp closed-form formula for Proposition 5.16 |
| [`DominantInvariance.lean`](Papers/arxiv_2511_07838/DominantInvariance.lean) | Assumption 1 and word-level arborification invariance for Proposition 5.16 (even, aligned, and same-parity dispersion regimes) |
| [`DominantExamples.lean`](Papers/arxiv_2511_07838/DominantExamples.lean) | Four sharpness counterexamples for Proposition 5.16 and the Section 5 cubic NLS verification example on $T_1, T_2, T_3$ |
| [`DiscretisationExamples.lean`](Papers/arxiv_2511_07838/DiscretisationExamples.lean) | Section 5 discretisation example ($T_1$ and $T_3$ at $n = 2, r = 2$), adaptive-splitting condition counterexample, and both faithful repairs recovering $(\Pi^{n,2} T_3)(t) = -t^2/2$ |

## Paper-to-Lean Correspondence

Entries of the form `Module.decl` below indicate the defining file `<Module>.lean` and the
declaration `Papers.arxiv_2511_07838.<decl>` (all declarations live directly in
`namespace Papers.arxiv_2511_07838`).

| Paper Reference (`arXiv:2511.07838`) | Primary Lean Declarations (`Module.decl`) |
| :--- | :--- |
| Sec. 2, Tree phase definition | `DecoratedTrees.treePhase`, `DecoratedTrees.forestPhase` |
| Sec. 2, Proposition 2.2 (decorated-tree B-series) | `DuhamelTrees.treeSeries`, `DuhamelError.tsum_norm_sub_treeSeries_le`, `DuhamelError.norm_sub_treeSeries_le` |
| Sec. 3, Proposition 3.1 (coassociativity) | `CoproductCoassoc.deltaBCK_coassoc_projA` |
| Sec. 3, Proposition 3.2 (integral decomposition) | `OscillatoryIntegrals.treeOsc_eq_rootCorolla_integral`, `OscillatoryIntegrals.hasDerivAt_treeOsc_of_t2` |
| Sec. 4, Proposition 4.1 (integration by parts) | `IntegrationByParts.prop_inte_parts_general`, `IntegrationByParts.prop_inte_parts_nls` |
| Sec. 4, Mould character & shuffle-morphism property | `NormalFormCharacters.mouldChar`, `NormalFormCharacters.mouldCharLin_shuffleMul` |
| Sec. 5, Dominant projection definition | `AdaptiveSplitting.projDom`, `AdaptiveSplitting.projLow` |
| Sec. 5, Word dominant/lower phase definition | `AdaptiveSplitting.wordDom`, `AdaptiveSplitting.wordLow` |
| Sec. 5, Regularity-adaptive splitting definition | `AdaptiveSplitting.adaptWordDom`, `AdaptiveSplitting.adaptWordLow` |
| Sec. 5, Cubic NLS adaptive-splitting example | `AdaptiveSplitting.adaptWordDom_nlsCorollaPhase_two`, `AdaptiveSplitting.adaptWordDom_nlsCorollaPhase_six` |
| Sec. 5, Definition 5.4 (normal-form characters $\Psi^{n,r}_{m,a}$) | `NormalFormCharacters.psiExpPoly`, `NormalFormCharacters.psiVal`, `NormalFormCharacters.psiVal_eq_sum_validTrajs`, `NormalFormCharacters.psiInterm` |
| Sec. 5, Normal-form character example | `PartialDerivative.ex_psi_zero_one`, `PartialDerivative.ex_psi_one_zero`, `PartialDerivative.ex_psi_approx_bound` |
| Sec. 5, Proposition 5.6 (derivative of $\Pi$) | `CoproductCoassoc.hasDerivAt_forestOsc_eq_deltaBCK` |
| Sec. 5, Proposition 5.7 (one-step derivative & remainder) | `PartialDerivative.partial_derivative_expPoly`, `PartialDerivative.partial_derivative_eq_sub`, `PartialDerivative.norm_psiRem_le` |
| Sec. 5, Proposition 5.8 (iterative normal-form expansion) | `NormalFormExpansion.taylor_phi`, `NormalFormExpansion.norm_taylorPhiStepRem_le` |
| Sec. 5, Corollary 5.9 (arborification normal-form expansion) | `NormalFormExpansion.main_corollary` |
| Sec. 5, Theorem 5.10 (recursive approximation & local error) | `LowRegularityScheme.approxTreeOsc`, `LowRegularityScheme.localErrConst`, `LowRegularityScheme.norm_treeOsc_sub_approxTreeOsc_le`, `LowRegularityScheme.norm_treeOsc_sub_adaptApproxTreeOsc_le` |
| Sec. 5, Corollary 5.11 (low-regularity schemes) | `MainLowRegularityScheme.lowRegScheme`, `MainLowRegularityScheme.main_low_schemes`, `AdaptiveLowRegularityScheme.adaptLowRegScheme`, `AdaptiveLowRegularityScheme.main_low_schemes_adaptive`, `AdaptiveSchemeWitnesses.kdvConstWave_main_low_schemes_adaptive`, `AdaptiveSchemeWitnesses.planeKdvLinearWave_main_low_schemes_adaptive` |
| Sec. 5, Physical-space local error remark | `MainLowRegularityScheme.fourierEval`, `MainLowRegularityScheme.local_error_physical`, `AdaptiveLowRegularityScheme.local_error_physical_adaptive`, `AdaptiveSchemeWitnesses.kdvConstWave_local_error_physical_adaptive`, `AdaptiveSchemeWitnesses.planeKdvLinearWave_local_error_physical_adaptive` |
| Sec. 5, Discretisation example ($T_1$ and $T_3$) | `DiscretisationExamples.adaptApproxTreeOsc_nlsDiscT1_closed`, `DiscretisationExamples.approxTreeOsc_nlsExT3_two_remOrder`, `DiscretisationExamples.adaptApproxTreeOsc_nlsExT3_two_four` |
| Sec. 5, Tree dominant phase & Assumption 1 | `DominantFormula.treeDom`, `DominantFormula.SatisfiesAssumption1` |
| Sec. 5, Proposition 5.16 & cubic NLS verification example | `DominantFormula.treeDom_eq_dominant_formula`, `DominantInvariance.wordDom_eq_dominant_formula`, `DominantInvariance.satisfiesAssumption1_of_even_dispersion`, `DominantExamples.satisfiesAssumption1_nls_ex_T3` |

## Formalization Notes

- **Title**: *Derivation of resonance-based schemes via normal forms*
- **Author**: Yvain Bruned
- **Source**: `arXiv:2511.07838v2` (`Low_regularity_scheme_normal.tex`)

All items below concern compiled mathematical statements or computations in `arXiv:2511.07838`
that require repair or refinement relative to the printed text under the paper's standing
assumptions. Each discrepancy is backed by a compiling genuine-carrier counterexample and a sharp
repaired theorem in `Papers/arxiv_2511_07838/` under standard Lean axioms.

---

### 1. Section 2 — Elementary differential $\Upsilon[T_3](v)$ for cubic NLS

- **Printed statement**: In the display following the list of trees in $\mathcal{T}_0^{\le 2, k}$
  for cubic NLS, the paper writes
  $$\Upsilon[T_3](v) = 4 \bar{v}_{k_1} v_{k_2} v_{k_3} \bar{v}_{k_4} v_{k_5}.$$
- **Mathematical issue**: The depicted tree $T_3$ has a conjugated inner $\mathfrak{t}_2$ edge
  whose three leaf children have parities $(0, 1, 1)$ (giving $v_{k_1}\bar{v}_{k_2}\bar{v}_{k_3}$),
  while the two outer leaf children at the root are unconjugated (giving $v_{k_4} v_{k_5}$). The
  printed monomial $\bar{v}_{k_1} v_{k_2} v_{k_3} \bar{v}_{k_4} v_{k_5}$ corresponds to $T_2$,
  not $T_3$.
- **Counterexample**: `ElementaryDifferentials.elemDiff_nlsT3_paper_typo_counterexample` (with
  $v_{k_1} = i$ and $v_{k_2} = v_{k_3} = v_{k_4} = v_{k_5} = 1$, giving
  $\Upsilon[T_3](v) = 4i \ne -4i$).
- **Repaired result**: `ElementaryDifferentials.elemDiff_nlsT2` and
  `ElementaryDifferentials.elemDiff_nlsT3` ($\Upsilon[T_3](v) = 4 v_{k_1}\bar{v}_{k_2}\bar{v}_{k_3} v_{k_4} v_{k_5}$).

---

### 2. Section 3 — Derivation rule for the grafting adjoint $\curvearrowright^*$

- **Printed statement**: The paper prints the product rule for the dual grafting map
  $\curvearrowright^*$ on forests $F_1, F_2$ with left-factor multiplication
  $(F_2 \otimes \mathbf{1})$ and $(F_1 \otimes \mathbf{1})$.
- **Mathematical issue**: Grafting into a forest product $F_1 F_2$ acts on one factor while
  leaving the untouched factor in the right tensor slot (trunk), so the adjoint must multiply by
  $(\mathbf{1} \otimes F_2)$ and $(\mathbf{1} \otimes F_1)$. Using $(F_2 \otimes \mathbf{1})$
  breaks both grafting duality and Proposition 3.1 (Section 3).
- **Counterexample**: `CoproductCoassoc.printed_graftAdj_violates_coassoc` (explicit violation of
  Proposition 3.1 on a forest of two letters).
- **Repaired result**: `ForestAlgebra.graftAdj_mul` and
  `CoproductCoassoc.deltaBCK_coassoc_projA`.

---

### 3. Section 4 — Proposition 4.1 (integration-by-parts identity)

- **Printed statement**:
  $$\frac{t^n}{n!} i^n \Phi_{\mathrm{low}}^n e^{i t \Phi_{\mathrm{dom}}} \bar{v}_{k_1} v_{k_2} v_{k_3}
    = \sum_{m=0}^{n} \frac{t^{n-m}}{(n-m)!} \partial_t\!\left(
        i^{n-m-1} \frac{\Phi_{\mathrm{low}}^n}{\Phi_{\mathrm{dom}}^{m+1}}
        e^{i t \Phi_{\mathrm{dom}}} \bar{v}_{k_1} v_{k_2} v_{k_3}\right) + \dots$$
- **Mathematical issues**: Two independent errors appear in the displayed identity:
  1. Placing $t^{n-m}/(n-m)!$ outside $\partial_t(\cdot)$ omits the product-rule term
     $(t^{n-m-1}/(n-m-1)!)(\dots)$ that telescopes across $m$; $t^{n-m}/(n-m)!$ must stand inside
     $\partial_t(\cdot)$.
  2. The phase power $i^{n-m-1}$ has the wrong sign for odd $m$: dividing by $i\Phi_{\mathrm{dom}}$
     and negating in integration by parts multiplies by $-1/i = i$, yielding $i^{n+m-1}$ (which
     matches the $i^{p+q-1}$ factor later used in Section 5 Definition 5.4 and Proposition 5.7).
- **Counterexamples**: `IntegrationByParts.prop_inte_parts_printed_outer_counterexample` and
  `IntegrationByParts.prop_inte_parts_printed_sign_counterexample` (both evaluated on 1D cubic NLS
  frequencies $k_1 = 1, k_2 = 0, k_3 = -1$, $\Phi_{\mathrm{dom}} = \Phi_{\mathrm{low}} = 2$,
  $n = 1$, $t = 0$, $v_{k_j} \equiv 1$).
- **Repaired result**: `IntegrationByParts.prop_inte_parts_general` and
  `IntegrationByParts.prop_inte_parts_nls`.

---

### 4. Section 5 — Definition 5.4 (normal-form characters)

- **Printed statements**:
  1. The Taylor-index condition writes the equality $p_j = r + j - 1 - m_j$ rather than the
     inequality $0 \le p_j \le r + j - 1 - m_j$.
  2. When $\mathscr{F}^{n,r}_{\mathrm{dom}} = 0$, the convention $q_j = -1$ substituted literally
     into $i^{p_j + q_j - 1}$ produces $i^{p_j - 2} = -i^{p_j}$ instead of $+i^{p_j}$.
  3. The intermediate-character base formula prints
     $\Psi^{n,r}_{m,0}(w) = +i|\nabla|^\alpha(w)\mathbf{1}_{m=0} e^{it\mathscr{F}(w)}$ instead of
     $\Psi^{n,r}_m(w) = -i|\nabla|^\alpha(w)\mathbf{1}_{m=0} e^{it\mathscr{F}(w)}$.
- **Mathematical issues**:
  1. Imposing the equality $p_j = r + j - 1 - m_j$ omits the $(p = 0, q = 0)$ term in the
     normal-form character example ($r = 1$, $n = 2$), violating its approximation bound.
  2. Using $i^{p_j - 2} = -i^{p_j}$ reverses the sign of the zero-dominant Taylor monomial
     $\frac{(i t \Phi_{\mathrm{low}})^p}{p!}$, violating Proposition 5.7.
  3. Using $+i$ in the base formula negates the single-letter base case of Proposition 5.7,
     contradicting $\partial_t \Psi^{n,0}_{1,0}([T])(0) = -i$.
- **Counterexamples**: `PartialDerivative.def_Phi_p_equality_counterexample`,
  `PartialDerivative.def_Phi_q_neg_one_sign_counterexample`, and
  `PartialDerivative.def_Phi_itermediate_psi_bis_sign_counterexample`.
- **Repaired result**: `NormalFormCharacters.psiStepFactor`, `NormalFormCharacters.psiVal`,
  `NormalFormCharacters.psiVal_eq_sum_validTrajs`, `NormalFormCharacters.psiInterm`, and
  `PartialDerivative.ex_psi_zero_one` / `ex_psi_one_zero` / `ex_psi_approx_bound`.

---

### 5. Section 5 — Proof of Proposition 5.6

- **Printed step**: In the proof of Proposition 5.6, the Leibniz expansion writes
  $(\mathbf{1} \otimes \prod_{j \ne \ell} T_j)$ instead of
  $(\prod_{j \ne \ell} T_j \otimes \mathbf{1})$.
- **Mathematical issue**: The left tensor factor carries the undifferentiated upper forest
  evaluated by $\Pi$, while the right factor carries the single differentiated corolla $T_r \in A$.
  Swapping the factors places a multi-tree forest in the right slot, where the single-corolla
  derivative map vanishes.
- **Counterexample**: `CoproductCoassoc.partial_t_pi_printed_swap_counterexample` (on the
  two-tree forest $\{T, T\}$ at $t = 1$, where the true derivative is $-2$ while the swapped
  tensor evaluates to $0$).
- **Repaired result**: `CoproductCoassoc.hasDerivAt_forestOsc_eq_deltaBCK`.

---

### 6. Section 5 — Proposition 5.7, Proposition 5.8, and Corollary 5.9

- **Printed statement**: Proposition 5.7 truncates both sums over $m$ at $m \le r$, and
  Proposition 5.8 / Corollary 5.9 carry the same upper limit $m \le r$.
- **Mathematical issue**: Appending a letter $T$ to a word $w$ of length $|w|$ adds up to one
  monomial degree in $t$ (when $\mathscr{F}_{\mathrm{dom}} = 0$) or increases the Taylor index
  $p \le r + |w| - m$, so $\Psi^{n,r}_m(w)$ is supported on $0 \le m \le r + |w|$ and
  $\Psi^{n,r}_{m,a}(Tw)$ is supported on $0 \le m \le r + |w| + 1$. Truncating at $m \le r$ drops
  nonzero leading-order terms in both the zero-dominant and nonzero-dominant regimes. (In Theorem
  5.10, where $r_T = r - |T|_{\mathrm{ord}}$, the upper bound is $r_T + |T|_{\mathrm{ord}} = r$,
  so the final scheme formula in Theorem 5.10 is unaffected.)
- **Counterexamples**:
  `PartialDerivative.partial_derivative_printed_sum_bound_zero_dom_counterexample` and
  `PartialDerivative.partial_derivative_printed_sum_bound_nonzero_dom_counterexample`.
- **Repaired results**: `PartialDerivative.partial_derivative_expPoly`,
  `PartialDerivative.partial_derivative_eq_sub`, `PartialDerivative.norm_psiRem_le`,
  `NormalFormExpansion.taylor_phi`, and `NormalFormExpansion.main_corollary`.

---

### 7. Section 5 — Reduced coproduct $\tilde{\Delta}_{\mathrm{BCK}}$ in Corollary 5.9 and the Section 5 discretisation example

- **Printed statement**: Corollary 5.9 defines
  $\tilde{\Delta}_{\mathrm{BCK}} T = \Delta_{\mathrm{BCK}} T - \mathbf{1} \otimes T$, and
  Part 1 of the Section 5 discretisation example writes
  $\tilde{\Delta}_{\mathrm{BCK}} T_1 = T_1 \otimes \mathbf{1}$.
- **Mathematical issue**: Subtracting $\mathbf{1} \otimes T$ drops the order-$|T|_{\mathrm{ord}}$
  term $\mathbf{1} \otimes T$ and retains the order-$0$ term $T \otimes \mathbf{1}$ (whose right
  slot $\mathbf{1}$ vanishes under $\mathfrak{a}_p$ for $p \ge 1$). In fact, the proof of Corollary
  5.9 and the subsequent calculations in the Section 5 discretisation example use
  $\tilde{\Delta}_{\mathrm{BCK}} T = \Delta_{\mathrm{BCK}} T - T \otimes \mathbf{1}$, for which
  $\sum_{p=1}^{|T|_{\mathrm{ord}}} (\mathrm{id} \otimes \mathfrak{a}_p)\Delta_{\mathrm{BCK}} T
   = (\mathrm{id} \otimes \mathfrak{a})\tilde{\Delta}_{\mathrm{BCK}} T$.
- **Counterexample**: `NormalFormExpansion.main_corollary_printed_reducedDelta_counterexample`
  (cubic NLS corolla $T_1$).
- **Repaired results**: `CoproductCoassoc.reducedDeltaBCK`,
  `CoproductCoassoc.sum_lTensor_arboOrd_deltaBCK`, and `NormalFormExpansion.main_corollary`.

---

### 8. Section 5 — Discretisation example (Part 2) vs. the adaptive-splitting condition

- **Printed statements**:
  1. The regularity-adaptive splitting definition checks the condition
     $(r + \ell + 1 - m_\ell)\deg(\mathscr{F}(T_\ell) + \mathscr{F}^{n,r}_{\mathrm{dom}}) \le n$.
  2. In Part 2 of the Section 5 discretisation example ($n = 2$, $r = 2$, $r_{T_3} = 2 - 2 = 0$),
     the text asserts $\mathscr{F}^{2,0}_{\mathrm{dom}}(T_1, 0) =
     \mathscr{F}^{2,0}_{\mathrm{dom}}(T_2, 0) = 0$ citing $\deg(\mathscr{F}(T_i)) = 2 \le 2$, and
     prints $\mathscr{F}^{2,0}_{\mathrm{low}}(T_2 T_1, m0) = \mathscr{F}(T_2) +
     \mathscr{F}^{2,0}_{\mathrm{low}}(T_1, 0) = \mathscr{F}(T_2)$ for all $m \in \{0, 1, 2\}$,
     concluding $(\Pi^{2,2} T_3)(t) = -t^2/2$.
- **Mathematical issues**:
  1. Under the printed adaptive-splitting threshold with $n = 2$, $r = 0$, $\ell = 1$, $m_1 = 0$,
     the multiplier is $r + \ell + 1 - m_1 = 2$, giving $2 \cdot 2 = 4 > 2$. Hence the dominant
     phases of $T_1$ and $T_2$ do **not** vanish under that threshold, and
     $(\Pi^{2,2} T_3)(t) \ne -t^2/2$. The paper's explanation $\deg(\mathscr{F}(T_i)) = 2 \le 2$
     corresponds to the actual Taylor-remainder exponent $r + \ell - m_\ell$ (which equals $1$ at
     $r = 0, \ell = 1, m_1 = 0$, matching the remainder bound in `PartialDerivative.psiRemBound`),
     or alternatively to $n = 4$ under the printed formula.
  2. For the length-2 word $T_2 T_1$ at $m = 0$, **both** $(r + \ell + 1 - 0)\cdot 2 = 6 > 2$ and
     $(r + \ell - 0)\cdot 2 = 4 > 2$ fail; only $m \ge 1$ (in particular $m = 1$, the sole weight
     entering the state of $\Psi^{n,0}$) triggers the zero-dominant branch. In addition, the display
     prints $+\mathscr{F}^{2,0}_{\mathrm{low}}(T_1, 0)$ where the regularity-adaptive splitting
     definition adds $+\mathscr{F}^{2,0}_{\mathrm{dom}}(T_1, 0) = 0$.
- **Counterexample**: `DiscretisationExamples.discretisation_int_printed_cond_split_counterexample`
  (in $d = 1$, $k = (1, 0, 0, 1, 0)$, $t = \pi$, showing `adaptApproxTreeOsc 2 0 ... 1 nlsExT2 π = 0 ≠ -iπ`, `adaptApproxTreeOsc 2 0 ... 2 nlsExT3 π = iπ/4 ≠ -π^2/2`, and nonzero dominant phase at $m = 0$).
- **Repaired results**: `DiscretisationExamples.approxTreeOsc_nlsExT3_two_remOrder` (using the
  true Taylor-remainder threshold $r + \ell - m_\ell$) and
  `DiscretisationExamples.adaptApproxTreeOsc_nlsExT3_two_four` (using the literal adaptive-splitting
  threshold at its exact full-Taylor threshold $n = 4$), both recovering all identities of Part 2
  including $(\Pi^{n,2} T_3)(t) = -t^2/2$.

---

### 9. Section 5 — Proposition 5.16 (dominant phase formula and Assumption 1)

- **Printed statement**: For a word $w = T_n \dots T_1$ appearing in the decomposition of
  $\mathfrak{a}(T)$ with $T$ a decorated tree, Proposition 5.16 asserts
  $$\mathscr{F}_{\mathrm{dom}}(T) = \mathscr{F}_{\mathrm{dom}}(w)
    = 2^{1-\sigma}\Bigl((-1)^{b_r} k_r + \sum_{j=1}^m (-1)^{b_j}\ell_j\Bigr)^\sigma$$
  with $(1 + \sigma) a_r \equiv \sigma b_r \pmod 2$ and
  $(1 + \sigma) a_j + 1 \equiv \sigma b_j \pmod 2$, without excluding nonzero lower-degree terms
  in $\mathcal{L}(\nabla)$ when $I_T = \emptyset$ or imposing leaf-parity alignment for odd
  $\sigma$.
- **Mathematical issues** (four independent discrepancies):
  1. **Unsatisfiable printed parity congruences for even $\sigma$**: When $\sigma$ is even,
     $\sigma b_r \equiv 0 \pmod 2$ and $\sigma b_j \equiv 0 \pmod 2$, so
     $(1+\sigma)a_r \equiv 0$ and $(1+\sigma)a_j + 1 \equiv 0 \pmod 2$ force $a_r \equiv 0$ and
     $a_j \equiv 1$, leaving no solution for conjugated roots ($a_r = 1$) or unconjugated leaves
     ($a_j = 0$).
  2. **Missing leading sign factor $(-1)^{a_r(1+\sigma)}$**: On a conjugated root edge ($a_r = 1$)
     with even $\sigma$ (e.g. 1D cubic NLS, $\sigma = 2$), the dominant phase carries leading sign
     $(-1)^{a_r(1+\sigma)} = -1$, whereas the printed formula has leading coefficient $+2^{1-\sigma}$
     for every $b_r, b_j$.
  3. **Lower-order dispersion terms when $I_T = \emptyset$ (`oppLeaves T = 0`)**: If
     $\mathcal{L}(\nabla)$ contains a nonzero lower-degree term (e.g. $\mathcal{L}(k) = k^4 + k^2$)
     and no opposite-parity leaf exists (`oppLeaves T = 0`), then the degree-$\sigma$ part cancels
     completely, exposing the lower-degree part and breaking both the closed formula and
     Assumption 1. The sharp condition is `oppLeaves T ≠ 0 ∨ L.lowerPart = 0`.
  4. **Odd dispersion orders $\sigma \ge 3$ (e.g. KdV, $\sigma = 3$)**: When $\sigma$ is odd and
     $T$ has leaves of both parities without alignment, the top-degree slice of the root corolla
     phase is a mixed-sign sum ($2 k_1^3 - 2 k_2^3$), making $\mathcal{P}_{\mathrm{dom}}(\mathscr{F}(T_r)) = 0$
     and yielding $\mathscr{F}_{\mathrm{dom}}(w) = -2 k_1^3 \ne -2 k_2^3 = \mathscr{F}_{\mathrm{dom}}(T)$,
     so Assumption 1 fails.
- **Counterexamples**:
  - `DominantExamples.proof_dis_printed_congruence_unsatisfiable`
  - `DominantExamples.proof_dis_printed_formula_sign_counterexample`
  - `DominantExamples.proof_dis_lowerPart_counterexample`
  - `DominantExamples.oddSigmaCounterex_invariants_and_phases` (concluding both
    `wordDom ≠ treeDom` and `¬ SatisfiesAssumption1`)
- **Repaired results**:
  - Tree-level dominant phase formula: `DominantFormula.treeDom_eq_dominant_formula`,
    `DominantFormula.dominant_formula_eq_root_sub_leaves`.
  - Word-level arborification invariance & Assumption 1:
    `DominantInvariance.wordDom_eq_dominant_formula`,
    `DominantInvariance.wordDom_eq_dominant_formula_of_aligned`,
    `DominantInvariance.satisfiesAssumption1_of_even_dispersion`,
    `DominantInvariance.satisfiesAssumption1_of_aligned_dispersion`,
    `DominantInvariance.satisfiesAssumption1_of_sameParity_dispersion`.
  - Cubic NLS verification example: `DominantExamples.satisfiesAssumption1_nls_ex_T3`.
