# Renormalising Feynman Diagrams with Multi-Indices (`arXiv:2501.08151v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Renormalising Feynman diagrams with multi-indices*
- **Author(s)**: Yvain Bruned, Yingtong Hou
- **Copyright**: Copyright © 2025 Yvain Bruned, Yingtong Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08151 (`arXiv:2501.08151v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory formalizes Yvain Bruned and Yingtong Hou, *Renormalising Feynman diagrams with
multi-indices* (`arXiv:2501.08151v3`, `multi_indices_QFT.tex`), in
Lean 4 (`Papers.arxiv_2501_08151`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Every compiled definition, proposition, lemma, theorem, corollary, Hopf/comodule algebraic
structure, and concrete worked example in Sections 1–5 is proved directly on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`Graph`, `Graph.Connected`, `Graph.Iso`, `MvPolynomial`,
`HopfAlgebra`, `LeftComodule`, `Polynomial.hermite`, `ProbabilityTheory.multivariateGaussian`,
`Finpartition.IsPairing`, `PowerSeries.exp`, `PowerSeries.logOf`, and exponential/logarithmic Bell
polynomials), together with concrete non-vacuous Gaussian field witnesses over `[0, 1]` and
`[0, 1]^3` (`isCenteredGaussianField_trig`, `isCenteredGaussianField_const`,
`isCenteredGaussianField_const3D`). Five local source formula discrepancies—all repairable while
preserving every main theorem—are documented with standard-Lean-axiom counterexamples and sharp
repairs under [`## Formalization Notes`](#formalization-notes).

---

## Verification

```bash
lake build
```

All declarations in `Papers/arxiv_2501_08151/` live inside `namespace Papers.arxiv_2501_08151`
and export cleanly through [`Papers/arxiv_2501_08151.lean`](Papers/arxiv_2501_08151/).

---

## Module Architecture

| Module | Source section(s) | Core definitions & theorems |
| :--- | :--- | :--- |
| `FeynmanDiagram.lean` | §2.1–2.2, §3.1, §4.1 | `ConcreteDiagram`, `DiagramIso`, `DiagramAut`, `FeynmanDiagram` ($\mathbf{F}$), `diagramDeg`, `symmFactorF`, `DiagramForestAlg` ($\langle \mathcal{F} \rangle$), `innerF`, `forestInnerF`, `tensorInnerF` |
| `SubgraphDegree.lean` | §2.1–2.2 | `piF`, `piFAlg`, `activeVerts`, `subgraphDeg`, `HasPosSubgraphDeg`, `hasPosSubgraphDeg_iff_forall_nonempty` |
| `SpanningTreeBounds.lean` | §2.2 (`prop:divergence_degree`) | `kruskalTree`, `kruskalClosure`, `exists_tree_change_of_vars`, `normCone`, `lintegral_normCone_le` |
| `DivergenceDegree.lean` | §2.2 (`prop:divergence_degree`) | `integrableOn_concretePiF`, `exists_bound_piF`, `piF_bounded_of_hasPosSubgraphDeg` |
| `DiagramCoproduct.lean` | §2.3, §4.2 | `AdmissibleSubforest`, `inducedSubdiagram`, `contract`, `deltaF`, `deltaFMinus`, `deltaFMinusUnproj`, `deltaFHat`, `antipodeF` |
| `NestedContraction.lean` | §2.3, §4.2 | `diagramDeg_eq_contract_add_extractedForest`, `isNegDegDiagram_of_contract`, `deltaFHat_comp_projNegF`, nested quotient/subdiagram isomorphisms |
| `DiagramCoassoc.lean` | §4.2 (`L2780–2788`, `L2950–2981`) | `deltaFMinusAlg_coassoc`, `deltaFHat_coassoc` |
| `MultiIndex.lean` | §3.1 (`def:map_P`, `prop:injective_P`, `prop:adjoint_P_Phi`) | `RawMultiIndex`, `MultiIndex` ($\mathbf{M}$), `countingMap` ($\Phi$), `multiDeg`, `symmFactorM`, `hatSymmFactorM`, `mapP`, `mapPAlg` ($\mathcal{P}$), `prop_injective_P`, `prop_adjoint_P_Phi` |
| `MultiIndexAlgebra.lean` | §3.2 (`LOT_coproduct2`, `multiple_insertion`) | `derivD`, `insertM`, `simInsertMRaw`, `extractCoeffM`, `deltaM`, `deltaMMinus`, `deltaMHat`, `antipodeM`, `antipodeMHat`, `tensorInnerM_deltaM_eq_rawInnerM` |
| `DiagramInsertion.lean` | §2.3 (`eq:def_insertion`, `def:rules`, `def:insertion_FD`) | `cutVertex`, `simGraft`, `insertFFull`, `simInsertFFull`, `simInsertF`, `IsRuleDiagram`, `insertFRule`, `simInsertFRule` |
| `HalfEdgePairing.lean` | §4.1 (`def:auto_group`, `def:iso_group`, `prop:Sta_Orb`) | `PreIsoGroup`, `DiagramIsoGroup`, `LooplessPairing`, `pairingGraph`, `concreteBanana`, `concreteFGIII` |
| `ForestPairing.lean` | §4.1 (`prop:Sta_Orb`, `eq:P_map_function`) | `forestPairingCount`, `diagramPairingCount`, `prop_Sta_Orb`, `mapP_eq_sum_diagramPairingCount`, sunset `\FGIII` checks |
| `InsertionMorphism.lean` | §3.2 (`prop:morphism`, `L2062–2120`) | `counting_map_morphism`, `prop_morphism`, `tensorInnerM_deltaM_eq_forestInnerM_simInsertM` |
| `ExtractionWitness.lean` | §4.1 (`them: adjoint_Feyman`, `eq:mn`) | `ExtractWitness`, `InsertWitness`, `extractCountFull_mul_symmFactorF` |
| `InsertionDuality.lean` | §4.1–4.2 (`them: adjoint_Feyman`, `L2780–2788`) | `tensorInnerF_deltaFFull_eq_forestInnerF_simInsertFFull`, `adjoint_feynman`, `adjoint_feynman_bar_some`, `projNegF_comp_mapPAlg` |
| `HermiteWick.lean` | §3 (`lemma:expectation`) | `scaledHermite`, `wick_prod_scaledHermite`, `lemma_expectation`, `lemma_expectation_cov` |
| `WickGaussian.lean` | §3, §4.1 (`eq:pairing_problem`, `eq:valuation_M`, `coro:commute`) | `IsCenteredGaussianField`, `eq_expectation`, `eq_pairing_problem`, `piM`, `coro_commute`, `coro_commute_alg`, non-vacuous 1D Gaussian witnesses, Note 1 (`erratum1_unadjusted_piM_ne`) |
| `DiagramHopf.lean` | §2.3, §4.2 | `NegDegDiagramSubalg`, `HopfAlgebra ℝ (NegDegDiagramSubalg d ℓ)`, `LeftComodule`, `DiagramChar`, `bphzCharF`, `renormFHat`, `renormMapF_mul`, Note 2 (`deltaFMinusUnproj_erratum2Dipole_not_mem_subalg`, `deltaFMinusUnproj_coassoc_fails`) |
| `Renormalisation.lean` | §4.2 (`them:main`, `them:main2`, `main_diagram`) | `deltaM_mapPAlg` (`them:main2`), `deltaMMinusAlg_coassoc`, `deltaMHat_coassoc`, `renormMHat`, `renormFHat_comp_mapPAlg`, `renorm_commute_theorem` (`them:main`) |
| `MultiIndexHopf.lean` | §4.2 (`L2944–2985`) | `NegDegMultiSubalg`, `HopfAlgebra ℝ (NegDegMultiSubalg d ℓ)`, `MultiIndexChar`, `pullbackCharP`, `renormMapM_mul`, `renormMapF_comp_mapPAlg`, Note 2 (`deltaMMinusUnproj_erratum2MultiIndex_not_mem_subalg`, `deltaMMinusUnproj_coassoc_fails`) |
| `RenormOrderExample.lean` | §4.2 (`L2971–2985`) | `erratum5Diagram`, `erratum5MultiIndex` ($z_5^2 z_4$), `deltaF_erratum5Diagram`, Note 5 (`renormMapF_comp_ne_mul`, `exists_renormMapF_comp_ne_mul`, `renormMapM_comp_ne_mul`, `exists_renormMapM_comp_ne_mul`) |
| `Section2Examples.lean` | §1–2 (`L205–425`, `L1648–1854`) | `loopless_one_vertex_empty`, `isoL_eq_isoR`, `piF_{fgIII,fgIItwice,fgVI,fgIIIplus}_eq`, `piF_{yII,fgIItwice}_phi43_bounded`, `deltaF_fgIIIplus_phi43`, Note 4 (`antipodeF_fgIIIplus_phi43_ne_rec`), `insertFRule_fgIII_yII_phi43` |
| `CumulantExpansion.lean` | §4.2 (`prop:cumulant_F`, `L2793–2841`) | `upsilonF`, `upsilonM`, `diagramMomentSeries`, `interactionMoment_eq_completeBellPoly`, `prop_cumulant_F`, `coeff_logOf_diagramMomentSeries_multi` |
| `ExponentialRenormSeries.lean` | §4.2 (`prop:exponential`) | `hatSymmFactorM`, `gammaCoeffAt`, `gammaReal`, `gammaPoly`, `renormCumulantSeriesM`, `shiftedCumulantTerm`, `shiftedCumulantPoly` |
| `ExponentialRenormAdj.lean` | §4.2 (`prop:exponential`, `L2874–2939`) | Graded adjoint $\hat{M}_\mathbf{M}^*$, `upsilonM_dual_renormMHatRule` |
| `ExponentialRenorm.lean` | §4.2 (`prop:exponential`, `L2845–2939`) | `prop_cumulant_M`, `prop_exponential_multi`, `prop_exponential_diagram`, `prop_exponential_subcritical_coeff`, `prop_exponential_subcritical_trunc` |
| `PhiFourDiagrams.lean` | §5.3 (`L507–584`, `L3228–3240`) | `z4DoubleCycle` ($\ZIVI$), `z4DoubleMatchK4` ($\ZIVII$), `z4TwoBananas` ($\ZIV$), exact symmetry factors (`128, 32, 144`) |
| `PhiFourCoproduct.lean` | §5.1–5.2 (`eq:coproduct_example`, `L3071–3140`) | `phi43Rule = {2, 4}`, `isNegDeg_phi43_of_le_four`, `deltaM_phi43_z4Pow`, `antipodeM_phi43_*`, `renormMHat_phi43_*` |
| `PhiFourExample.lean` | §5.1–5.2 (`L3143–3194`) | `gammaReal_phi43_{four,two,zero}`, `phi43_prop_exponential_diagram`, `phi43_renorm_measure_shift_trunc`, 3D unit-cube witness `isCenteredGaussianField_const3D`, Note 3 counterexamples & repair |
| `PhiFourMain2Example.lean` | §5.3 (`L3196–3245`) | Exact fibers, `\mathcal{P}` evaluations, `\Delta_\mathbf{F}` on `\ZIVI`, `\ZIVII`, `\ZIV`, `main2_example_z4Pow4_phi43` |

---

## Formalization Notes

All notes below concern compiled formulas in `multi_indices_QFT.tex` (`arXiv:2501.08151v3`). Each
item is witnessed by a public counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on genuine intended-domain objects, together with the
corresponding sharp repair restoring all downstream theorems.

1. **Forest-repetition symmetry factor in `eq:valuation_M` and `eq:prove` (`multi_indices_QFT.tex:2458–2465`, `multi_indices_QFT.tex:2491–2539`, `arXiv:2501.08151v3`)**:
   - **Statement discrepancy**: In `eq:valuation_M`, when subtracting disconnected contributions over
     unordered multi-index forests $\tilde{z}^{\tilde{\beta}} = \tilde{\prod}_{j=1}^m
     (z^{\beta_j})^{\tilde{\bullet}_\mathbf{M} r_j} \in \mathcal{M}$ with $n \ge 2$ and
     $\sum_{i=1}^n \beta_i = \beta$, the displayed formula multiplies by
     $\prod_{k \in \mathbb{N}} \binom{\beta(k)}{\beta_1(k), \ldots, \beta_n(k)}$ without dividing
     by the forest-repetition factor $\prod_{j=1}^m r_j!$. Because the sum runs over unordered
     forests $\tilde{z}^{\tilde{\beta}}$ rather than ordered $n$-tuples, omitting $1 / \prod_{j=1}^m r_j!$
     overcounts any forest with repeated factors ($r_j \ge 2$). In `multi_indices_QFT.tex:2512–2526`
     of the proof of `coro:commute`, the factor cancels against
     $S_\mathbf{M}(\tilde{z}^{\tilde{\beta}}) = \prod_{j=1}^m r_j!\, S_\mathbf{M}(z^{\beta_j})^{r_j}$
     only when that $1 / \prod_{j=1}^m r_j!$ denominator is present in `eq:valuation_M` and
     `eq:prove`.
   - **Lean counterexample**: On the constant unit-variance Gaussian field
     `Papers.arxiv_2501_08151.isCenteredGaussianField_const` over $[0, 1] \subset \mathbb{R}$
     evaluated at $z_2^4$ (`z2_4`), the unique decomposition with $n \ge 2$ is $(z_2^2)^{\tilde{\bullet}_\mathbf{M} 2}$
     ($r_1 = 2$). The literal unadjusted formula `piMUnadjusted` gives `36`
     (`Papers.arxiv_2501_08151.erratum1_piMUnadjusted_z2_4`), whereas
     $\Pi_\mathbf{F}(\mathcal{P}(z_2^4)) = 48$
     (`Papers.arxiv_2501_08151.erratum1_piFAlg_mapPAlg_z2_4`), established in
     `Papers.arxiv_2501_08151.erratum1_unadjusted_piM_ne` (`WickGaussian.lean`).
   - **Repair**: Including $1 / \prod_{j=1}^m r_j!$ yields the canonical symmetry ratio
     $S_\mathbf{M}(z^\beta) / S_\mathbf{M}(\tilde{z}^{\tilde{\beta}})$
     (`rawSymmFactorM_div_forestSymmFactorM` and `piM`), evaluating to `48` on $z_2^4$
     (`erratum1_piM_z2_4`) and proving `coro:commute` (`coro_commute`, `coro_commute_alg`).

2. **Left primitive projection in $\Delta_\mathbf{F}^-$ and $\Delta_\mathbf{M}^-$ (`multi_indices_QFT.tex:2707–2708` vs. `main_diagram` at `multi_indices_QFT.tex:2780–2788` and `multi_indices_QFT.tex:2949–2985`, `arXiv:2501.08151v3`)**:
   - **Statement discrepancy**: Section 4.2 (`multi_indices_QFT.tex:2707–2708`) keeps non-negative-degree
     primitive terms unprojected in $\Delta_\mathbf{F}^-$ and $\Delta_\mathbf{M}^-$. Retaining
     $\Gamma \otimes \emptyset_\mathbf{F}$ (or $z^\beta \otimes \emptyset_\mathbf{M}$) when
     $\deg > 0$ causes $\Delta_\mathbf{F}^-$ and $\Delta_\mathbf{M}^-$ to leave
     $\langle \mathcal{F}_- \rangle \otimes \langle \mathcal{F} \rangle$ and
     $\langle \mathcal{M}_- \rangle \otimes \langle \mathcal{M} \rangle$ (contrary to
     `main_diagram` at `L2780, L2785`) and breaks left-comodule coassociativity
     (`L2954–2956`, `L2977–2985`).
   - **Lean counterexamples**:
     - For diagrams in $\Phi^4_3$ ($d = 3, \ell = -1$), the 2-edge dipole `erratum2Dipole` has
       degree $+1 > 0$ (`diagramDeg_erratum2Dipole`);
       `Papers.arxiv_2501_08151.deltaFMinusUnproj_erratum2Dipole_not_mem_subalg`,
       `Papers.arxiv_2501_08151.deltaFMinusUnproj_coassoc_fails`, and
       `Papers.arxiv_2501_08151.deltaFMinusUnproj_coassoc_hat_fails` (`DiagramHopf.lean`) refute
       range closure and coassociativity for the unprojected coproduct.
     - For multi-indices in $\Phi^4_3$, `erratum2MultiIndex` ($z_2^2$) has degree $+1 > 0$
       (`multiDeg_erratum2MultiIndex`);
       `Papers.arxiv_2501_08151.deltaMMinusUnproj_erratum2MultiIndex_not_mem_subalg`,
       `Papers.arxiv_2501_08151.deltaMMinusUnproj_coassoc_fails`, and
       `Papers.arxiv_2501_08151.deltaMMinusUnproj_coassoc_hat_fails` (`MultiIndexHopf.lean`)
       establish the corresponding failures.
   - **Repair**: Projecting the left primitive term to $\pi_\mathbf{F}^-(\Gamma) \otimes \emptyset_\mathbf{F}$
     (`deltaFMinus`) and $\pi_\mathbf{M}^-(z^\beta) \otimes \emptyset_\mathbf{M}$ (`deltaMMinus`)
     ensures landing in `NegDegDiagramSubalg d ℓ ⊗[ℝ] DiagramForestAlg` and
     `NegDegMultiSubalg d ℓ ⊗[ℝ] MultiIndexForestAlg`, restores coassociativity and Hopf axioms
     (`DiagramHopf.lean`, `Renormalisation.lean`, `MultiIndexHopf.lean`), and leaves $\hat{M}_\mathbf{F}$
     and $\hat{M}_\mathbf{M}$ unchanged (`renormFHat_eq_unproj`, `renormMHat_eq_unproj`).

3. **Prefactor and exponent typos in the $\Phi^4_3$ cumulant re-indexing (`multi_indices_QFT.tex:3149–3161`, `arXiv:2501.08151v3`)**:
   - **Statement discrepancy**: At `multi_indices_QFT.tex:3149–3152`, the $n \ge 4$ summand omits the
     prefactor $\frac{(-\alpha)^n}{n!}$ from `L3144`, displaying $\hat{M}_\mathbf{M}(z_4^n)$
     instead of $\frac{(-\alpha)^n}{n!} \hat{M}_\mathbf{M}(z_4^n)$. At `multi_indices_QFT.tex:3157`,
     under $p = n - m$, $q = n - 2m$, and $\beta = 8\alpha^2 \Pi_\mathbf{M}(z_3^2)$, the display
     prints $(-\alpha)^p$ instead of $(-\alpha)^q$, differing from $\frac{1}{p!}(-\beta z_2 - \alpha z_4)^p$
     at `L3160`. (Summing `L3156–3161` from $p = 0$ also includes $1, z_2, z_4$ outside `MultiIndex`
     and $z_2 z_4$ whose valuation $\Pi_\mathbf{M}$ vanishes, whereas the $n \ge 2$ cumulant series
     carries vertex order $p \ge 2$.)
   - **Lean counterexamples** (`PhiFourExample.lean`):
     `Papers.arxiv_2501_08151.phi43_erratum3_prefactor_ne` and
     `Papers.arxiv_2501_08151.phi43_const3D_erratum3_prefactor_ne` ($n = 4, \alpha = 1$ on the 3D
     constant Gaussian field) refute the omitted prefactor;
     `Papers.arxiv_2501_08151.phi43_erratum3_exponent_ne` and
     `Papers.arxiv_2501_08151.phi43_const3D_erratum3_exponent_z2Cube_ne` ($z_2^3$ at $p = 3, q = 0$)
     witness the $(-\alpha)^p$ vs. $(-\alpha)^q$ mismatch.
   - **Repair**: Restoring $(-\alpha)^n / n!$ (`phi43_renormMHat_term_of_four_le`) and replacing
     $(-\alpha)^p$ with $(-\alpha)^q$ (`phi43_erratum3_binomial_repaired`) recovers
     `phi43_coeff_logOf_shifted_eq` and `phi43_renorm_measure_shift_trunc` matching `L3165`
     (`renormalisation_measure2`).

4. **Recursive antipode formula `eq:antipode1` applied outside $\mathbf{F}_-$ (`multi_indices_QFT.tex:1775`, `arXiv:2501.08151v3`)**:
   - **Statement discrepancy**: Equation `eq:antipode1` (`multi_indices_QFT.tex:1704–1710`, `1732–1733`)
     defines $\mathcal{A}_\mathbf{F} : \langle \mathcal{F}_- \rangle \to \langle \mathcal{F} \rangle$
     on $\mathbf{F}_-$ (and by `L2722`/`L3128` the twisted antipode is extended by $0$ outside
     negative degrees). In $\Phi^4_3$ ($d = 3, \ell = -1$), $\FGIIIplus$ has degree $+1 > 0$ so
     $\FGIIIplus \notin \mathbf{F}_-$ (`not_isNegDegDiagram_fgIIIplus_phi43`), whereas `L1775` writes
     $\mathcal{A}_\mathbf{F}(\FGIIIplus) = -\FGIIIplus + \FGIII \tilde{\bullet}_\mathbf{F} \YII$.
   - **Lean witness** (`Section2Examples.lean`):
     `Papers.arxiv_2501_08151.antipodeF_fgIIIplus_phi43` shows `antipodeF 3 (-1) (MvPolynomial.X fgIIIplus) = 0`,
     `Papers.arxiv_2501_08151.antipodeF_rec_fgIIIplus_phi43` verifies the recursive expression, and
     `Papers.arxiv_2501_08151.antipodeF_fgIIIplus_phi43_ne_rec` proves they disagree.

5. **Composition order of renormalisation maps $M_{f} \circ M_{g}$ (`multi_indices_QFT.tex:2971–2975`, `arXiv:2501.08151v3`)**:
   - **Statement discrepancy**: Line `2971` defines character convolution by
     $f_\mathbf{M} \star_\mathbf{M}^- g_\mathbf{M} := (f_\mathbf{M} \otimes g_\mathbf{M})\hat{\Delta}_\mathbf{M}^-$
     and line `2975` defines $M_{f_\mathbf{M}} := (f_\mathbf{M} \otimes \mathrm{id})\Delta_\mathbf{M}^-$
     (with the analogous diagram definitions at `L2977–2985`), then writes
     $M_{f_\mathbf{M}} \circ M_{g_\mathbf{M}} = M_{f_\mathbf{M} \star_\mathbf{M}^- g_\mathbf{M}}$.
     Because $\Delta_\mathbf{M}^-$ and $\Delta_\mathbf{F}^-$ are **left** comodule coactions
     (`(id ⊗ Δ⁻)Δ⁻ = (Δ̂⁻ ⊗ id)Δ⁻`), sequential contraction on the left reverses composition order
     to the anti-homomorphism law $M_{g} \circ M_{f} = M_{f \star^- g}$. Since $\hat{\Delta}_\mathbf{F}^-$
     and $\hat{\Delta}_\mathbf{M}^-$ are non-cocommutative, the literal forward order at `L2975` is false.
   - **Lean counterexamples** (`RenormOrderExample.lean`):
     In $\Phi^4_3$ ($d = 3, \ell = -1$), the 3-vertex 7-edge diagram `erratum5Diagram`
     (edge multiplicities $(3, 2, 2)$, multi-index `erratum5MultiIndex` = $z_5^2 z_4 \in \mathbf{M}_-$)
     satisfies $\Delta_\mathbf{F}(\mathrm{erratum5Diagram}) = \FGIII \otimes \FGIV$ (`deltaF_erratum5Diagram`).
     Taking diagram characters `erratum5CharF₁` ($\delta_{\FGIII}$) and `erratum5CharF₂` ($\delta_{\FGIV}$),
     together with their $\mathcal{P}$-pullbacks `erratum5CharM₁` and `erratum5CharM₂` in
     $\mathcal{G}_\mathbf{M}^-$,
     `Papers.arxiv_2501_08151.renormMapF_comp_ne_mul` / `Papers.arxiv_2501_08151.exists_renormMapF_comp_ne_mul`
     and `Papers.arxiv_2501_08151.renormMapM_comp_ne_mul` / `Papers.arxiv_2501_08151.exists_renormMapM_comp_ne_mul`
     prove $M_f \circ M_g \ne M_{f \star^- g}$ on both $\mathcal{G}_\mathbf{F}^-$ and $\mathcal{G}_\mathbf{M}^-$.
   - **Repair**: Reversing the composition order gives the exact algebraic laws
     `renormMapF_mul` (`renormMapF (f * g) = (renormMapF g).comp (renormMapF f)`, `DiagramHopf.lean`)
     and `renormMapM_mul` (`renormMapM (f * g) = (renormMapM g).comp (renormMapM f)`, `MultiIndexHopf.lean`).

---
