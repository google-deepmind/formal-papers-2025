# Clique Number of XOR-Powers of Kneser Graphs (`arXiv:2510.01509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zoltán Füredi, András Imolay, and Ádám Schweitzer, *Clique Number of XOR-Powers of Kneser Graphs* (`arXiv:2510.01509v1`, DOI: https://doi.org/10.37236/14969).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Clique number of xor-powers of Kneser graphs*
- **Author(s)**: Zoltán Füredi, András Imolay, Ádám Schweitzer
- **Copyright**: Copyright © 2026 Zoltán Füredi, András Imolay, Ádám Schweitzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01509 (`arXiv:2510.01509v1`, updated 2025-10-03); DOI: https://doi.org/10.37236/14969; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and explicit constructions in `Furedi_Imolay_Schweitzer_kneser_xor_products.tex` (`arXiv:2510.01509v1`) are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved hypotheses on proved theorems.

- **Graph XOR-product foundations**: General binary XOR products (`SimpleGraph.xorProd`), finite indexed XOR products (`SimpleGraph.piXorProd`), and $n$-th XOR powers (`SimpleGraph.xorPow`) on Mathlib `SimpleGraph` carriers live in `PaperLib/Combinatorics/SimpleGraph/XorProduct.lean`.
- **Open conjectures**: Conjecture 1.2 (`ExactTwoPowerCliqueConjecture`), Conjecture 1.5 (`HigherPowerOrderConjecture`), and the inline $\gamma(k) = 0$ conjecture in Section 2.2 (`CrossIntersectingSharpBoundConjecture`) are formalized as `Prop` predicates inside `namespace Papers.arxiv_2510_01509`, accompanied by unconditional proofs of their settled special cases ($k = 1$, $1 \le \ell \le 4$, and $k = 2$ respectively). None of the paper's theorems depend on these conjecture predicates.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2510_01509` and are re-exported by `Papers/arxiv-2510.01509.lean`:

| Module | Source Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2510.01509/Basic.lean` | §1.1, §1.2, §1.5 | $f_\ell(n, k)$ (`kneserXorCliqueNum`), monotonicity, $\lfloor n/k \rfloor \le f_2(n, k)$, $\ell$-semi-intersecting families (`IsSemiIntersecting`), exact clique-hypergraph correspondence, and $f_2(n, 1) = n$. |
| `Papers/arxiv-2510.01509/TwoPowersLower.lean` | §1.2 (`eq11`), §2.1 | Central binomial parity, explicit complement-and-$k \times k$-lattice construction, and $f_2(n, k) \ge \lfloor n/k \rfloor + \binom{2k}{k}\frac{k}{2} - k$ in $\mathbb{N}$ (`kneserXorCliqueNum_two_ge`) and $\mathbb{R}$ (`kneserXorCliqueNum_two_ge_real`). |
| `Papers/arxiv-2510.01509/CrossIntersectingError.lean` | §2.2 | $k$-uniform cross-intersecting matchings (`IsCrossIntersectingMatching`), $d_i \le k$ (`card_le_of_isCrossIntersectingMatching`), explicit error sequence $\gamma(k)$ (`crossIntersectingError`), small-$k$ evaluations, and exponential decay (`crossIntersectingError_le_exponential`, `tendsto_crossIntersectingError`). |
| `Papers/arxiv-2510.01509/PermutationBlocks.lean` | §2.2 | Block-precedence ordering predicate $X <_\pi Y$ (`pairOrd`) and exact factorial-binomial permutation counts (`card_pairOrd_general`, `card_pairOrd_disj4`, `card_pairOrd_chain3`, `card_pairOrd_join3`, `card_pairOrd_fork3`). |
| `Papers/arxiv-2510.01509/CrossIntersecting.lean` | §2.2 (`cross-int`, `eq221`) | Inclusion-exclusion / Bonferroni proof of Lemma 2.1 (`sum_card_mul_pred_le_of_isCrossIntersectingMatching`, `exists_exponential_bound_crossIntersectingMatching`), `CrossIntersectingSharpBoundConjecture`, unconditional $k = 2$ bound, and `Fin 4` equality witness. |
| `Papers/arxiv-2510.01509/TwoPowers.lean` | §1.2 (`maintheorem`, `eq12`, `conj_exact`), §2.3 (`gyenge`) | Degree dichotomy Lemma 2.2 (`degree_le_or_degree_le_of_two_mul_cube_lt`), greedy star-peeling upper bound (`kneserXorCliqueNum_two_le`), constants $c(k)$ (`kneserXorSupExcess`) and $c_\infty(k)$ (`kneserXorLimsupExcess`) with boundedness guards, $c(k) = \Theta(k\binom{2k}{k})$ (`isTheta_kneserXorSupExcess`), Theorem 1.1 (`maintheorem`), and Conjecture 1.2 (`ExactTwoPowerCliqueConjecture`). |
| `Papers/arxiv-2510.01509/CompleteGraphsUpper.lean` | §3.1 (`th_1_upper`, `lemma_1`), §3.3 | Isomorphism $KG(n, 1) \cong K_n$ on indexed XOR products, $\mathbb{F}_2$ characteristic vectors (`setCharVec`), Lemma 3.2 unique odd linear dependency (`eq_one_of_linear_dep_isSemiIntersecting_odd`, `eq_one_of_sum_setCharVec_eq_zero_of_odd`), Theorem 3.1 (`cliqueNum_piXorProd_top_le`), and Section 3.3 projective-plane tightness $f_\ell(\ell - 1, 1) = (\ell - 1)^2$ (`kneserXorCliqueNum_eq_sq_of_existsFiniteProjectivePlane`). |
| `Papers/arxiv-2510.01509/CompleteGraphsLower.lean` | §1.3 (`th_1`), §3.2 (`th_1_lower`, `le:fusion`) | $\ell$-cores (`IsCore`), core enlargement (`coreFamily`), Lemma 3.4 core fusion (`ExistsCoreOfType.fusion`), base cores $\mathcal{B}_3, \mathcal{B}_4, \mathcal{B}_5$ and mod-$4$ families, Theorem 3.3 (`cliqueNum_piXorProd_top_ge`), and Theorem 1.3 (`kneserXorCliqueNum_one_right_bounds`). |
| `Papers/arxiv-2510.01509/GeneralPowers.lean` | §1.4 (`thm_generalpowers`, `eq13`, `eq14`), §4.1, §4.2 | Vertex-link recurrences (`mul_kneserXorCliqueNum_le`, `kneserXorCliqueNum_even_le`), inductive upper bound (`kneserXorCliqueNum_le_general`), Hamming-matrix partition lower bound (`pow_div_le_kneserXorCliqueNum`), Theorem 1.4 (`thm_generalpowers`), exact $\Theta(n^{\lfloor \log_2(\ell+1)\rfloor})$ order for $1 \le \ell \le 4$ (`isTheta_kneserXorCliqueNum_of_le_four`), and Conjecture 1.5 (`HigherPowerOrderConjecture`). |
