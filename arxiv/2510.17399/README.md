# Ramsey Regularity Implies No MAD Families Without Uniformization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper by **Jialiang He, Jintao Luo, and Shuguo Zhang**, *Ramsey regularity implies no MAD families without uniformization* (`arXiv:2510.17399v1`, compiled LaTeX source `mybibtex.tex`).

## Source & Attribution

- **Title**: *Ramsey regularity implies no MAD families without uniformization*
- **Author(s)**: Jialiang He, Jintao Luo, Shuguo Zhang
- **Copyright**: Copyright © 2025 Jialiang He, Jintao Luo, Shuguo Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17399 (`arXiv:2510.17399v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate claims, theorems, and corollaries in `mybibtex.tex` (`arXiv:2510.17399v1`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. All declarations live inside `namespace Papers.arxiv_2510_17399`, built directly on canonical shared carriers (`Descriptive.InfSubNat`, `Descriptive.IsCompletelyRamsey`, `Descriptive.IsVitaliSet`, `Set.IsIndependentFamily`, `Topology.IsMaximalAlmostDisjointFamily`, `Set.IsFreeIdeal`, `Set.IsMaximalIdealAD`, and `MeasureTheory.AnalyticSet`).

## Module Map

| File | Mathematical content |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2510_17399/Defs.lean) | Ramsey property, boldface/good pointclasses, MAD families, Hamel bases, maximal independent families, `SetIdeal`, `finSetIdeal`, `edIdeal` ($\mathcal{ED}$), and `edFinIdeal` ($\mathcal{ED}_{\mathrm{fin}}$) |
| [MathiasConjecture.lean](Papers/arxiv_2510_17399/MathiasConjecture.lean) | Sequence disjointification, coding map `tildeMap`, Claims 1 & 2, Theorems 1 & 2, Silver's theorem on analytic sets, and Mathias' analytic MAD theorem |
| [VitaliAndEdMad.lean](Papers/arxiv_2510_17399/VitaliAndEdMad.lean) | Ideal-MAD bridge, Theorem 3(1) (Vitali sets and Hamel bases), Theorem 3(3) ($\mathcal{ED}$-MAD and $\mathcal{ED}_{\mathrm{fin}}$-MAD families), and analytic corollaries |
| [IndependentFamily.lean](Papers/arxiv_2510_17399/IndependentFamily.lean) | Alternating-interval coding and Theorem 3(2) (no maximal independent family in $\Gamma$) |
| [FubiniIdeal.lean](Papers/arxiv_2510_17399/FubiniIdeal.lean) | Fubini sums/products, `FubiniTree`, countable ranks `< ω₁`, iterated Fubini ideals `finAlphaIdeal α` ($\mathbf{Fin}^\alpha$), and existence of $\mathcal{I}$-MAD families |
| [FinAlphaEval.lean](Papers/arxiv_2510_17399/FinAlphaEval.lean) | Continuous tree-indexed coding map `evalSet`, ideal-positivity, and branch-splitting lemmas |
| [FinAlphaMad.lean](Papers/arxiv_2510_17399/FinAlphaMad.lean) | Tree-indexed Claims 1 & 2, Theorem 3(4) (no Dedekind-infinite $\mathbf{Fin}^\alpha$-MAD family for $\alpha < \omega_1$), analytic corollary, and combined Theorem 3 |

## Main Formalized Results

| Source result (`mybibtex.tex`) | Lean declaration (`Papers.arxiv_2510_17399.*`) |
|:--- |:--- |
| Silver's theorem (Section 1, line 52) | `analyticSet_isCompletelyRamsey`, `analyticSet_hasRamseyProperty`, `pointclassHasRamseyProperty_analyticSet` |
| Theorem 1 (Section 1, lines 63–65) | `no_madFamily_of_ramsey` |
| Mathias' analytic MAD theorem (Section 1, line 67) | `no_analytic_madFamily` |
| Theorem 2 (Section 2, lines 78–81) | `no_dedekindInfinite_madFamily_of_ramsey` |
| Disjointification & coding map (Section 2, lines 85–91) | `disjointifySeq`, `tildeMap`, `continuous_tildeMap` |
| Claim 1 & Claim 2 (Section 2, lines 97–135) | `claim_one`, `claim_two` |
| Set $P \in \Gamma$ (Section 2, lines 137–139) | `pSet`, `pSet_mem_pointclass` |
| Theorem 3(1): Vitali sets & Hamel bases (Section 3, line 168) | `no_vitaliSet_of_ramsey`, `hamelBasis_vitaliSet_mem_pointclass`, `no_hamelBasis_of_ramsey` |
| Theorem 3(2): Maximal independent families (Section 3, line 169) | `no_maximalIndependentCantorFamily_of_ramsey`, `no_maximalIndependentFamily_of_ramsey` |
| Theorem 3(3): $\mathcal{ED}$-MAD & $\mathcal{ED}_{\mathrm{fin}}$-MAD (Section 3, line 170) | `no_dedekindInfinite_edMadFamily_of_ramsey`, `no_dedekindInfinite_edFinMadFamily_of_ramsey` |
| Analytic $\mathcal{ED}$-MAD & $\mathcal{ED}_{\mathrm{fin}}$-MAD corollary (lines 178–179) | `no_analytic_edMadFamily`, `no_analytic_edFinMadFamily` |
| Iterated Fubini ideals $\mathbf{Fin}^\alpha$ (Section 3, lines 171, 175–176) | `FubiniTree`, `finAlphaTree`, `FinAlphaSpace`, `finAlphaIdeal` |
| Theorem 3(4): $\mathbf{Fin}^\alpha$-MAD for $\alpha < \omega_1$ (Section 3, line 171) | `no_dedekindInfinite_fubiniTreeMad_of_ramsey`, `no_dedekindInfinite_finAlphaMad_of_ramsey`, `no_analytic_finAlphaMadFamily` |
| Theorem 3 combined statement (Section 3, lines 163–173) | `further_results` |
| Joint non-vacuity checks | `analyticSet_satisfies_goodPointclass_and_ramsey`, `exists_madFamily_not_analytic`, `exists_finAlphaMadFamily_not_analytic` |

## Formalization Notes

- **Target manuscript revision (`arXiv:2510.17399v1`, `mybibtex.tex`)**: This formalization targets `arXiv:2510.17399v1` (`mybibtex.tex`), covering Sections 1–3 in full (Theorems 1–2, Claims 1–2, Silver's theorem, Mathias' analytic MAD theorem, and all four parts of Theorem 3, `mybibtex.tex:163-173`, which appeared in `v1` and were omitted in later revisions of the preprint).
- **Good pointclass closure (`IsGoodPointclass`, `mybibtex.tex:59-60`)**: `mybibtex.tex:60` defines a *good* pointclass as a boldface pointclass closed under intersections and continuous images. `Defs.lean` (`IsGoodPointclass.iInter_mem`) formalizes intersection closure as closure under countable intersections on Polish spaces, matching the construction of $P \in \Gamma$ (`mybibtex.tex:137-139`, `pSet_mem_pointclass`) and the Theorem 3 arguments, and holding for all standard pointclasses considered (e.g., `MeasureTheory.AnalyticSet` and projective $\Sigma^1_n$ sets).
- **Choice in Theorem 1 (`no_madFamily_of_ramsey`, `mybibtex.tex:63-65, 82`)**: As noted in `mybibtex.tex:82`, Theorem 2 (`no_dedekindInfinite_madFamily_of_ramsey`) establishes the result for Dedekind-infinite MAD families without choice, and countable choice implies every MAD family is Dedekind-infinite. Under Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), `no_madFamily_of_ramsey` reduces to `no_dedekindInfinite_madFamily_of_ramsey` via `IsMadFamily.isDedekindInfinite`.
- **Iterated Fubini ideals (`finAlphaIdeal`, `mybibtex.tex:171, 175-176`)**: $\mathbf{Fin}^\alpha$ is constructed for countable ordinals $\alpha < \omega_1$ via well-founded `ℕ`-branching trees (`FubiniTree`), taking `zeroSetIdeal` at $\alpha = 0$ (where no infinite almost disjoint family exists, so Theorem 3(4) holds vacuously at `0`, while `exists_finAlphaMadFamily_not_analytic` witnesses non-vacuity for every $0 < \alpha < \omega_1$), Fubini product with `finSetIdeal` at successors, and Fubini sum along a cofinal sequence `limitCofinalSeq` at limit ordinals.
