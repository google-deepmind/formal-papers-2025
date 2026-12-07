# Markov's Conjecture on Integral Necklaces (`arXiv:2501.15550v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Fisac, *Markov's conjecture on integral necklaces* (`arXiv:2501.15550v3`, DOI `10.1112/blms.70178`, Bulletin of the London Mathematical Society, 2025).

All definitions, intermediate constructions, lemmas, propositions, theorems, and remarks from the compiled source paper are formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Main Results

| Paper Reference (`main.tex`) | Lean Declaration | Summary |
|---|---|---|
| Definition `def:smvar` (`main.tex:162–167`) | `Papers.arxiv_2501_15550.HasSmallVariation`, `IsPrimitiveNecklace`, `NecklaceN`, `NecklaceNPrime`, `NecklaceNStar` | Integer necklaces, small variation (`eq:smaVa`), primitivity, and the families $\mathcal{N}, \mathcal{N}', \mathcal{N}^*$. |
| Parameterization `[FL24, Prop. 2.8]` (`main.tex:135–136, 185–186`) | `Papers.arxiv_2501_15550.necklaceNEquivParamN`, `necklaceNEquivFareyUnit` | Bijection $\mathcal{N} \leftrightarrow \{(x,y,m) \in \mathbb{Z}_{>0}^3 \mid \gcd(x,y)=1\} \cup \{(1,0,m) \mid m \in \mathbb{Z}_{\ge 0}\}$. |
| Remark & Figures 1–2 (`main.tex:138–140, 174–203`) | `Papers.arxiv_2501_15550.christoffelNecklace`, `balancedWordOfList`, `thetaEquiv`, `exampleNecklaceList` | Christoffel/Sturmian stair correspondence, run-length reduction $\Theta : \mathcal{N}' \simeq \mathcal{N}^*$, and running example $[3,4,4,3,4,3,4,4,3,4,3,4]$. |
| Modular torus & $D_6$ isometries (`main.tex:152, 208–244`) | `Papers.arxiv_2501_15550.modularTorusGroup`, `ModularTorus`, `ModularTorusIsom`, `geodesicLength`, `IsSimpleClosedGeodesic` | Commutator subgroup $\Gamma_M = [\mathrm{PSL}(2,\mathbb{Z}), \mathrm{PSL}(2,\mathbb{Z})] \cong F_2$, quotient $\mathcal{M} = \mathbb{H}/\Gamma_M$, order-12 isometry group $D_6$, and hyperbolic geodesic lengths. |
| Theorem `thm:bus` (`[BS88, Thm. 6.2]`, `main.tex:246–259`) | `Papers.arxiv_2501_15550.buser_semmler_forward`, `buser_semmler_converse`, `simpleClosedGeodesic_classification` | Full classification of simple closed curves on the once-punctured torus into Types 1, 2, and 3 (small-variation exponent necklaces) and its converse. |
| Spectrum decomposition `eq:spec` (`main.tex:267–278, 305`) | `Papers.arxiv_2501_15550.theta`, `isomOrbit_zero_eq`, `isomOrbit_one_eq`, `isomOrbit_of_mem_necklaceNPrime_eq`, `simpleClosedGeodesic_spec_decomposition` | Exact $D_6$ orbit decomposition of oriented simple closed geodesics into multiplicities $6 = 4+2$, $6 = 2+4$, and $12 = 4+4+4$. |
| Lemma `lem:eta` (`main.tex:282–287`) | `Papers.arxiv_2501_15550.lemma_eta_trace`, `lemma_eta_of_mem_necklaceNStar` | Trace invariance $\mathrm{Trace}(L(LR)^{\eta_1}R \cdots L(LR)^{\eta_l}R) = \mathrm{Trace}(L(LR)^{n_1}R \cdots L(LR)^{n_k}R)$ under $\Theta$. |
| Proposition (`main.tex:313–319`) | `Papers.arxiv_2501_15550.runCount`, `traceFormulaRHS`, `wordTraceLR_eq_traceFormulaRHS` | Explicit closed-form combinatorial formula for $\mathrm{Trace}(L(LR)^{n_1}R \cdots L(LR)^{n_k}R)$ in terms of $\xi = 3+\sqrt{5}$, $\overline{\xi} = 3-\sqrt{5}$, and cyclic run counts $r(S)$. |
| Function $\Phi$ `eq:Phi` (`main.tex:116–122`) | `Papers.arxiv_2501_15550.Phi`, `Phi_pos`, `Phi_eq_formula` | Positive integer function $\Phi : \mathcal{N} \to \mathbb{Z}_{>0}$ and its exact closed-form real evaluation. |
| Remark `rk:spec` (`main.tex:402–407`) | `Papers.arxiv_2501_15550.simpleLengthSpectrum_eq`, `simpleLengthMultiplicity_zero`, `simpleLengthMultiplicity_one`, `simpleLengthMultiplicity_of_ne_singular`, `remark_rk_spec` | Explicit simple length spectrum $\mathcal{SS}(\mathcal{M})$ with exact multiplicities $6$, $6$, and $12$ expressed via $\Phi$. |
| Geometric uniqueness & Cohn correspondence (`[Coh71]`, `[MP08]`, `main.tex:152–154, 409`) | `Papers.arxiv_2501_15550.cohn_correspondence`, `GeometricMarkovUniqueness`, `markovUniquenessConjecture_iff_geometric`, `geometricMarkovUniqueness_iff_multiplicity`, `geometricMarkovUniqueness_iff_injective_Phi` | Bijection between Markoff numbers and traces $2\cosh(\ell_{\mathcal{M}}(\gamma)/2)/3$ of simple closed geodesics on $\mathcal{M}$, and equivalence between Markoff's uniqueness conjecture and geometric uniqueness. |
| Theorem `mainthm` (`main.tex:126–133`) | `Papers.arxiv_2501_15550.main_theorem`, `range_Phi_eq_markovNumbers` | Equivalence of Markoff's uniqueness conjecture (`Markoff.MarkovUniquenessConjecture`) with injectivity of $\Phi$ on $\mathcal{N}$, together with $\mathrm{Im}(\Phi) = \text{Markoff numbers}$. |

## Module Overview

### Shared Library Addition (`PaperLib/`)
- `PaperLib/NumberTheory/Markoff/Conjecture.lean`: Paper-independent definitions and characterizations of Markoff numbers (`Markoff.IsMarkovNumber`, `Markoff.markovNumbers`), local uniqueness (`Markoff.IsMarkovUniqueAt`), and Frobenius's Markoff uniqueness conjecture (`Markoff.MarkovUniquenessConjecture`), built on `TauCeti.NumberTheory.Markoff`.

### Paper Formalization (`Papers/arxiv_2501_15550/`)
- `MatrixWords.lean`: Matrices $L, R \in \mathrm{SL}(2, \mathbb{Z})$, generators $A, B$, block words $L(LR)^nR$, trace divisibility by $3$, Fricke trace identities, and $\theta$.
- `Necklaces.lean`: Integer necklaces (`Cycle ℤ`), small variation, primitivity, $\mathcal{N}, \mathcal{N}', \mathcal{N}^*$, and the Christoffel parameterization bijection.
- `NecklaceReduction.lean`: Run-length reduction $\Theta : \mathcal{N}' \simeq \mathcal{N}^*$, Lemma `lem:eta`, balanced Christoffel words, the running example, and Farey parameterizations.
- `TraceFormula.lean`: Cyclic run counts $r(S)$, diagonalization of $LR$ via $\xi = 3+\sqrt{5}$ and $\overline{\xi} = 3-\sqrt{5}$, and the trace expansion Proposition.
- `ModularTorusGroup.lean`: Commutator subgroup $\Gamma_M = [\mathrm{PSL}(2,\mathbb{Z}), \mathrm{PSL}(2,\mathbb{Z})]$ and the free-group isomorphism $F_2 \simeq \Gamma_M$ via Klein ping-pong.
- `ModularTorus.lean`: Quotient $\mathcal{M} = \mathbb{H}/\Gamma_M$, fundamental ideal quadrilateral, free action, parabolic/hyperbolic classification, geodesic lengths, and simple closed geodesics.
- `ModularTorusIsom.lean`: Order-12 dihedral isometry group $D_6$ acting faithfully by isometries on $\mathcal{M}$ and preserving simplicity and geodesic lengths.
- `MarkoffTreeBijection.lean`: Definition of $\Phi : \mathcal{N} \to \mathbb{Z}_{>0}$, Stern–Brocot and Cohn matrix trees, and the bijection $\mathcal{N} \simeq \text{OrderedMarkoffTriple}$ matching $\Phi$ with the maximum coordinate.
- `SimpleCurveWords.lean`, `WordNonLinking.lean`, `WordNonLinkingConverse.lean`, `WordNonLinkingDichotomy.lean`, `WordNonLinkingForward.lean`, `SimpleCurveBridge.lean`: Combinatorial cyclic-order non-linking characterization of simple closed geodesics on the ideal-boundary circle and its equivalence with geometric simplicity.
- `SimpleCurves.lean`: Homology/abelianization map `curveAb` and both directions of the Buser–Semmler classification (`thm:bus`).
- `SimpleCurveLengths.lean`: Homological injectivity on simple closed geodesics and explicit length/trace formulas for Type-1, exceptional `[1]`, and $\mathcal{N}'$ curves.
- `SimpleCurveOrbits.lean`: Exact $D_6$ orbit decomposition (`6`, `6`, `12` and `4+2`, `2+4`, `4+4+4`).
- `MainTheorem.lean`: Simple length spectrum multiplicity (`Remark rk:spec`), Cohn's correspondence, geometric Markoff uniqueness, Theorem `mainthm`, and concrete unconditional witnesses (`5` and `29`).
- `Papers/arxiv_2501_15550.lean`: Re-export entry point for all modules of this formalization.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Markov's conjecture on integral necklaces*
- **Author(s)**: David Fisac
- **Copyright**: Copyright © 2025 David Fisac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15550 (`arXiv:2501.15550v3`); DOI: https://doi.org/10.1112/blms.70178; Bulletin of the London Mathematical Society (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
