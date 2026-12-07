# On Bass' Conjecture of the Small Davenport Constant (`arXiv:2502.13409`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Guoqing Wang and Yang Zhao, *"On Bass' conjecture of the small Davenport constant"*,
`arXiv:2502.13409` (*Journal of Number Theory*, DOI `https://doi.org/10.1016/j.jnt.2025.06.009`).

None.

## Source & Attribution

- **Title**: *On Bass' conjecture of the small Davenport constant*
- **Authors**: Guoqing Wang and Yang Zhao (School of Mathematical Sciences, Tiangong University)
- **Copyright**: Copyright © 2025–2026 Guoqing Wang and Yang Zhao, retained under the Creative Commons Attribution 4.0 International License.
- **Source**: https://arxiv.org/abs/2502.13409 (`arXiv:2502.13409v1`; staged source version from arXiv; published in *Journal of Number Theory*, 2026-02-01, DOI: https://doi.org/10.1016/j.jnt.2025.06.009)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is and as-available without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2502.13409/` and `Papers/arxiv-2502.13409.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source paper by translating its mathematical definitions, lemmas, theorems, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Mathematical Scope & Verification Status

This directory contains a complete, `sorry`-free formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms or external pillar assumptions) of every definition, preliminary lemma, intermediate reduction, and main theorem in `arXiv:2502.13409`.

For a finite group $G$, the **small Davenport constant** $\mathsf{d}(G)$ (`Group.smallDavenport G`) is the maximum length of a sequence (multiset) over $G$ with no nonempty product-one subsequence (`Multiset.IsProdOneFree`). Wang and Zhao study the finite split metacyclic group

$$G_{m,n}^\star = \langle x, y \mid x^m = y^n = 1,\; x^{-1} y x = y^s \rangle$$

where $s$ has multiplicative order $m$ modulo $q$ for every prime divisor $q$ of $n$, proving:

1. **Direct problem (Theorem 1.1)**: $\mathsf{d}(G_{m,n}^\star) = m + n - 2$.
2. **Inverse problem (Theorem 1.2)**: a sequence $S$ over $G_{m,n}^\star$ of extremal length $|S| = m + n - 2$ is product-one-free if and only if:
   - when $G_{m,n}^\star \not\cong G_{2,3}$, $S = (x^a y^{b_1}) \cdots (x^a y^{b_{m-1}}) \cdot (y^c)^{[n-1]}$ for some $a, c, b_1, \ldots, b_{m-1} \in \mathbb{N}$ with $\gcd(a, m) = \gcd(c, n) = 1$;
   - when $G_{m,n}^\star \cong G_{2,3}$, either $S = x \cdot x y \cdot x y^2$ or $S = x y^b \cdot (y^c)^{[2]}$ with $b \in [0, 2]$ and $c \in [1, 2]$.

Both main theorems are proved inside `namespace Papers.arxiv_2502_13409` on the canonical semidirect-product carrier `Papers.arxiv_2502_13409.BassMetacyclicGroup m n s hs` (`SplitMetacyclicGroup`) and transferred along the explicit group isomorphism `Papers.arxiv_2502_13409.BassMetacyclicGroup.presentedEquiv` to the generator-and-relator presentation `PresentedGroup (Papers.arxiv_2502_13409.BassMetacyclicGroup.relators m n s)`.

---

## Module Structure & Source Correspondence

### Reusable Additive-Combinatorial Prerequisites (`PaperLib`)

| Paper item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Subsequence product sets $\Pi_k(S), \Pi(S)$, product-one-free & minimal product-one sequences, $\mathsf{d}(G)$ and $\mathsf{D}(G)$ (Section 2) | `Multiset.subseqProdSetOfCard`, `Multiset.subseqProdSet`, `Multiset.IsProdOneFree`, `Multiset.IsMinimalProdOne`, `Group.smallDavenport`, `Group.largeDavenport` | `PaperLib.Combinatorics.Additive.SmallDavenport` |
| Fundamental bounds $\mathsf{d}(G) + 1 \le \mathsf{D}(G) \le \lvert G \rvert$, abelian & cyclic evaluations (Section 1 & Section 3) | `Group.smallDavenport_add_one_le_largeDavenport`, `Group.largeDavenport_le_card`, `Group.smallDavenport_add_one_eq_largeDavenport_of_commGroup`, `Group.smallDavenport_eq_card_sub_one_of_isCyclic`, `Group.largeDavenport_eq_card_of_isCyclic` | `PaperLib.Combinatorics.Additive.SmallDavenport` |
| Lemma 2.1 (Kneser's Addition Theorem) | `Finset.kneser_list_mul`, `Finset.card_list_mul_stabilizer_sum_le`, `Finset.kneser_mul`, `Finset.card_add_card_le_card_mul_add_card_stabilizer` | `PaperLib.Combinatorics.Additive.IteratedKneser`, `PaperLib.Combinatorics.Additive.Kneser` |
| Lemma 2.2 (Kemperman / Qu–Li subset-sequence product bound) | `Finset.kemperman_card_add_card_sub_one_le_card_mul_of_unique_one`, `List.sublistProd`, `List.sum_card_le_card_sublistProd_of_one_notMem` | `PaperLib.Combinatorics.Additive.KempermanProduct` |
| Lemma 2.3 (Gao–Zhuang maximal product-one support lemma) | `Multiset.mem_sub_of_max_card_isProdOne`, `Multiset.one_le_count_sub_of_max_card_isProdOne` | `PaperLib.Combinatorics.Additive.SmallDavenport` |
| Lemma 2.4 (Gao–Geroldinger–Schmid cyclic extremal product-one-free inverse lemma, valid for all $n \ge 2$) | `Multiset.exists_replicate_pow_of_isProdOneFree_isCyclic`, `Multiset.isProdOneFree_card_sub_one_iff_of_isCyclic` | `PaperLib.Combinatorics.Additive.SmallDavenport` |

### Paper-Specific Modules (`Papers/arxiv-2502.13409/`, inside `namespace Papers.arxiv_2502_13409`)

| Module | Paper content | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.13409/Group.lean` | Section 3 setup (Eqs. (3.1)–(3.4)), presentation isomorphism, $G_{2,3} \cong D_3$, Lemma 3.1, Lemma 3.2 | `BassMetacyclicGroup`, `x`, `y`, `normalSubgroup`, `actingSubgroup`, `quotientHom`, `quotientEquiv`, `presentedEquiv`, `G23`, `g23MulEquivDihedralThree`, `nonempty_mulEquiv_G23_iff`, `modEq_one_of_ord_prime`, `gcd_pow_sub_one_eq_one`, `pow_eq_one_of_notMem_normalSubgroup`, `mem_of_zpow_pow_mem`, `mem_of_same_coset_zpow_pow`, `injOn_zpow_pow_of_ne_one`, `zpow_pow_ne_one_of_ne_one` |
| `Papers/arxiv-2502.13409/Direct.lean` | Section 1 specialization remark ($G_{m,q}$ and $G_{p,n}$), Theorem 1.1 lower bound, Theorem 1.2 necessity for (a) and (b) | `ord_prime_of_prime`, `ord_prime_of_prime_gcd_sub_one`, `ord_prime_of_prime_m_coprime`, `isProdOneFree_coset_add_replicate_y_pow`, `isProdOneFree_form_a`, `le_smallDavenport`, `isProdOneFree_g23_reflections`, `isProdOneFree_g23_coset_rep`, `isProdOneFree_g23_forms_of_orderOf` |
| `Papers/arxiv-2502.13409/Conjugation.lean` | Lemma 3.3, Lemma 3.4, Lemma 3.5 | `isProdOne_map_quotientHom_iff`, `exists_injOn_zpow_pow_mem_prodSet`, `card_le_ncard_prodSet_of_isMinimalProdOne_map`, `card_mul_le_ncard_prodSet_mul_subgroup`, `mul_zpow_pow_mem_prodSet_cons`, `iUnion_prodSet_mul_zpow_pow_subset_prodSet_cons`, `card_le_ncard_subseqProdSet_inter_normalSubgroup` |
| `Papers/arxiv-2502.13409/Reduction.lean` | Proof of Theorem 1.2 coset Kneser reduction (Eqs. (3.27)–(3.38)) | `count_le_sub_one_of_isProdOneFree_notMem_normalSubgroup`, `exists_nodup_triple_add_pairs_of_count_le`, `eq_two_of_coset_subseqProdSetOfCard_le`, `eq_three_of_isProdOneFree_coset_two`, `eq_two_and_three_of_isProdOneFree_coset` |
| `Papers/arxiv-2502.13409/Inverse.lean` | Proof of Theorem 1.1, Claim A, and full Proof of Theorem 1.2 + concrete witnesses on $(2, 3, -1)$, $(3, 7, 2)$, $(2, 9, -1)$, $(3, 133, 11)$ | `smallDavenport_le`, `smallDavenport_eq`, `presentedGroup_smallDavenport_eq`, `extremal_prodOneFree_decomposition`, `claimA_of_k_ge_one`, `isProdOneFree_form_a_iff`, `isProdOneFree_g23_iff`, `isProdOneFree_iff_of_card_eq`, `presentedGroup_isProdOneFree_iff_of_card_eq` |
| `Papers/arxiv-2502.13409.lean` | Umbrella module re-exporting all prerequisite and paper modules of the formalization | Re-exports `Kneser`, `IteratedKneser`, `KempermanProduct`, `SmallDavenport`, `Group`, `Direct`, `Conjugation`, `Reduction`, `Inverse` |
