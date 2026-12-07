# Formalization of *Dichotomy results for classes of countable graphs* (`arXiv:2512.09832v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization of Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko, and Dino Rossegger, *"Dichotomy results for classes of countable graphs"* (`arXiv:2512.09832v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Dichotomy results for classes of countable graphs*
- **Author(s)**: Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko, Dino Rossegger
- **Copyright**: Copyright © 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko, Dino Rossegger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09832 (`arXiv:2512.09832v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All definitions and theorems live in `namespace Papers.arxiv_2512_09832` and are exported by the umbrella module [`Papers/arxiv_2512_09832.lean`](Papers/arxiv_2512_09832/).

| Source result (`arXiv:2512.09832v2`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 3.1 (`definition:computablembeddabilitycondition`) | `ClassHasCEC`, `StructureHasCEC` | `ExistentialTypes.lean` |
| Definition 3.2 (`definition:sigmasmall`) | `IsSigmaSmall` | `ExistentialTypes.lean` |
| Proposition 3.3 (`proposition:P3free`) | `classHasCEC_free_pathGraph_three`, `isSigmaSmall_free_pathGraph_three` | `ExistentialDichotomy.lean` |
| Theorem 3.4 (`theorem:wqocondition`) | `sigma1Inf_equiv_finitaryExistential_of_wqo`, `isSigmaSmall_of_wqo` | `ExistentialTypes.lean` |
| Theorem 3.5 (`lemma:cographswqo`) | `wellQuasiOrdered_labeledFinCograph`, `wellQuasiOrdered_finExt_free_pathGraph_four`, `isSigmaSmall_free_pathGraph_four` | `KruskalCograph.lean`, `ExistentialTypes.lean` |
| Theorem 3.6 (`theorem:wqoimpliescec`) | `classHasCEC_of_wqo_computable`, `classHasCEC_free_pathGraph_four` | `ComputableEmbeddability.lean`, `ExistentialDichotomy.lean` |
| Proposition 3.7 (`prop:notsigmasmall`) | `not_isSigma2InfSmall_free_pathGraph_three`, `not_isSigma2InfSmall_free_pathGraph_four` | `ExistentialTypes.lean` |
| Lemma 3.8 (`lemma:forbiddenGH`) | `forbiddenGH_iff` | `Preliminaries.lean` |
| Theorem 3.9 (`theorem:graphsembeddable`) | `graphsembeddable_tfae` | `ExistentialDichotomy.lean` |
| Definitions 4.1–4.2 (`definition:borelreducibility`) | `BorelReducibleClass`, `OnTopBorel` | `TuringOperators.lean` |
| Theorem 4.3 (`theorem:cographborelcomplete`) | `borelReducibleClass_allGraphs_cotreeClass`, `onTopBorel_free_pathGraph_four` | `FriedmanStanley.lean` |
| Definitions 4.4–4.7 (`def:compfunc`, `def:effiso`, `def:cbf`, `def:ontopeffective`) | `ComputableFunctor`, `BorelFunctor`, `CBFReducible`, `BBFReducible`, `OnTopCBF`, `OnTopBBF` | `ComputableFunctors.lean` |
| Lemmas 4.10–4.11 (`claim:M`, `claim:S`) | Modular decomposition & robust strong modules for countable cographs | `CographModules.lean`, `DecompositionTree.lean` |
| Theorem 4.12 (`theorem:cotreescographsBBF`) | `cographCotreeBorelEquiv`, `bbfReducible_free_pathGraph_four_cotreeClass`, `bbfReducible_cotreeClass_free_pathGraph_four` | `CotreeBiInterpretation.lean` |
| Theorem 4.13 (`theorem:cotreesnotuniversal`) | `not_onTopBBF_free_pathGraph_four`, `not_onTopCBF_free_pathGraph_four` | `CotreeBiInterpretation.lean` |
| Theorem 4.14 (`theorem:universalcondition`) | `universalcondition_tfae`, `onTopCBF_freeClass_iff`, `onTopBBF_freeClass_iff` | `CycleFreeReduction.lean` |
| Theorem 4.15 (`theorem:characterizationborelcomplete`) | `characterizationborelcomplete_iff` | `BorelComplete.lean` |
| Theorem 4.16 (`theorem:p4borelnotbiinterpret`) | `p4_borel_not_biinterpret`, `onTopBorel_not_onTopBBF_iff` | `BorelComplete.lean` |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Embedding` (`↪g`), `SimpleGraph.Iso` (`≃g`), `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `FirstOrder.Language`, `FirstOrder.Language.Formula`, `Primrec`, `Computable`, `Measurable`, `Equiv.Perm`, `ZMod`.
- **TauCeti**:
  - `TauCeti.RelationalConfiguration` (`RelationalConfiguration`, `Language.graph`, `adjAtom`, `IsSimpleGraph`, `toSimpleGraph`, `isoSetoid`, `IsomorphismInvariant`)
  - `TauCeti.SetTheory.Descriptive.BorelReducibility` (`Setoid.BorelReducible`, `Setoid.IsSmooth`, `Setoid.isSmooth_iff`)
  - `TauCeti.SetTheory.Descriptive.EZero` (`TauCeti.eZero`, `TauCeti.not_isSmooth_of_borelReducible_eZero`)
  - `TauCeti.Computability.Oracle` (`Code`, `Code.eval`)

## Module Architecture

1. **Section 2 — Graph Preliminaries & Kruskal WQO**:
   - `KruskalCograph.lean`: Higman/Kruskal well-quasi-ordering for labeled cotrees and finite labeled cographs (Damaschke–Ding).
   - `Preliminaries.lean`: `FreeClass G`, `forbiddenGH_iff`, `induced_pathGraph_four_iff_no_cycle`, `proper_induced_pathGraph_four`, and cycle extraction.
2. **Section 3 — Existential Types & Computable Embeddability Dichotomy**:
   - `GraphFormulaCode.lean`: primitive-recursive coding of first-order graph formulas and satisfaction on finite graphs.
   - `ExistentialTypes.lean`: `ClassHasCEC`, `IsSigmaSmall`, `IsSigma2InfSmall`, WQO-to-`Σ`-smallness (Theorem 3.4), cograph `Σ`-smallness (Theorem 3.5), and failure of `Σ₂^inf`-smallness (Proposition 3.7).
   - `ComputableEmbeddability.lean`: effective WQO criterion for c.e.c. (Theorem 3.6).
   - `ExistentialDichotomy.lean`: c.e.c. for `Free(P₄)` and `Free(P₃)` (Proposition 3.3), cycle antichain family, and full Theorem 3.9 (`graphsembeddable_tfae`).
3. **Section 4 — Borel Reducibility & Bi-Interpretability Dichotomies**:
   - `CographModules.lean` & `DecompositionTree.lean`: strong modules, robust modules, and infinite cotree decomposition (Lemmas 4.10–4.11).
   - `TuringOperators.lean` & `ComputableFunctors.lean`: oracle Turing operators, `BorelReducibleClass`, `OnTopBorel`, computable/Borel functors, `CBFReducible`, `BBFReducible`, `OnTopCBF`, `OnTopBBF`, and complement invariance.
   - `CotreeFormulas.lean`, `CotreeFunctors.lean`, `CotreeBiInterpretation.lean`: Borel bi-interpretability between `CotreeClass` and `FreeClass (pathGraph 4)` (Theorem 4.12) and `ℤ/3ℤ` automorphism-group obstruction (Theorem 4.13).
   - `GraphCodingBase.lean`, `GraphCodingGeometry.lean`, `GraphCodingOps.lean`, `GraphCoding.lean`: computable bi-interpretability universality of `AllGraphs` (`allGraphs_onTopCBF`, `allGraphs_onTopBBF`, `allGraphs_onTopBorel`).
   - `CycleFreeBase.lean`, `CycleFreeWitness.lean`, `CycleFreePaths.lean`, `CycleFreeOps.lean`, `CycleFreeBundleOps.lean`, `CycleFreeReduction.lean`: `C_n`-free computable functor encoding of `AllGraphs` and Theorem 4.14 (`universalcondition_tfae`).
   - `FriedmanStanley.lean`: direct Friedman–Stanley Borel reduction from `AllGraphs` to `CotreeClass` and Theorem 4.3 (`onTopBorel_free_pathGraph_four`).
   - `BorelComplete.lean`: smoothness of `FreeClass (pathGraph 3)`, `E₀` obstruction, Theorem 4.15 (`characterizationborelcomplete_iff`), and Theorem 4.16 (`p4_borel_not_biinterpret`, `onTopBorel_not_onTopBBF_iff`).
