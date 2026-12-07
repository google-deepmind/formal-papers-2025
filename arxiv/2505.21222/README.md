# Sylow Subgroups for Distinct Primes and Intersection of Nilpotent Subgroups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesca Lisi and Luca Sabatini, *"Sylow subgroups for distinct primes and intersection of nilpotent subgroups"* (`arXiv:2505.21222v3`).

## Source & Attribution

- **Title**: *Sylow subgroups for distinct primes and intersection of nilpotent subgroups*
- **Author(s)**: Francesca Lisi, Luca Sabatini
- **Copyright**: Copyright © 2025 Francesca Lisi, Luca Sabatini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21222v3 (`arXiv:2505.21222v3`); DOI: https://doi.org/10.1016/j.jalgebra.2025.12.028; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2505_21222/` are formalized inside `namespace Papers.arxiv_2505_21222` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Main results proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Open Conjectures A, B, and C (`Group.SylowSynchronizationConjecture`, `Group.CoreSylowSynchronizationConjecture`, and `Group.OddOrderNilpotentFittingConjecture`) and their implication chain Conjecture A $\Rightarrow$ Conjecture B $\Rightarrow$ Conjecture C (`PaperLib.GroupTheory.SylowIntersection.Defs`).
  - **Theorem 1.1**: transitivity of the conjugation action on $\mathcal{DS}(G)$ for groups of order $p^\alpha q^\beta$, together with the three-prime counterexample $\mathbb{F}_7 \rtimes \mathbb{F}_7^\times$ of order $42 = 2 \cdot 3 \cdot 7$.
  - **Theorem 1.2**, **Corollary 1.3** (Sylow subgroups with $|P_i : O_{p_i}(G)| \le p_i$), **Lemmas 3.1–3.3**, and the $\mathrm{Sym}(4)$ sharpness witness.
  - **Theorem 1.4**, **Proposition 4.1**, and **Remark 4.2**: uniform $O(1/n)$ odd-prime and $\le 99/100$ $2$-Sylow conjugate-intersection bounds in $\mathrm{Sym}(n)$ and $\mathrm{Alt}(n)$, simultaneous Sylow trivial intersection and synchronization for all sufficiently large $n$, and exponential $(2/3)^n \to 0$ decay of good elements in $\mathrm{Sym}(3)^n$.
  - **Theorem 1.5** and **Lemma 4.3**: simultaneous core-intersection synchronization $P_i \cap P_i^x = O_{p_i}(G)$ with $x \in F(G)$ for all finite metanilpotent groups $G$ of odd order (proved unconditionally under standard Lean axioms since every finite metanilpotent group is solvable).
  - **Theorem 2.1**, **Lemma 2.2**, **Lemma 2.4**, **Theorem 2.8** (via the Baer–Suzuki theorem), Brodkey's theorem, the wreath product sharpness family $H_0 \wr C_n$, and the solvable odd-order forms of **Theorem 2.5** (Itô), **Theorem 2.7** (Bialostocki), **Lemma 2.9** (Mann), and **Lemma 2.10**.
- **Additional megatheorem-backed odd-order background results**:
  - The general odd-order statements of **Theorem 2.5** (Itô), **Theorem 2.7** (Bialostocki), **Lemma 2.9** (Mann), and **Lemma 2.10** additionally invoke the Feit–Thompson Odd Order Theorem (`Group.isSolvable_of_odd_natCard` in `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`).
- **Divergences and omitted external background theorem**:
  - Cited background **Theorem 2.6** (Mazurov–Zenkov 1996, *Algebra and Logic* 35, 236–240) — a CFSG-dependent literature theorem reported in Section 2.2 and not used in any proof in this paper (Theorem 1.4 proves `HasSylowCoreIntersection` for large $\mathrm{Sym}(n)$ and $\mathrm{Alt}(n)$ directly from Proposition 4.1) — is not formalized in full generality across all finite simple groups. Instead, `Papers/arxiv_2505_21222/NilpotentIntersections.lean` proves the unconditional special cases for abelian (prime-order cyclic) finite simple groups (`hasSylowCoreIntersection_of_isPrimeCyclicSimple`), $A_5$ (`hasSylowCoreIntersection_alternatingGroup_fin_five`), and sufficiently large alternating groups $A_n$ (`exists_hasSylowCoreIntersection_alternatingGroup_of_large`) under standard Lean axioms.

## Axioms

This formalization uses zero `sorry`s, zero custom axioms, and depends only on the following axioms (verified by `lake exe axioms --root Papers`):

- Standard Lean 4 foundational axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `PaperLib` megatheorem: `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (Order-Preserving Classification of Finite Simple Groups), used solely via the Feit–Thompson Odd Order Theorem (`Group.isSolvable_of_odd_natCard`) in the general odd-order declarations of `Papers/arxiv_2505_21222/NilpotentIntersections.lean` (`hasSylowCoreIntersectionAt_of_odd`, `hasSylowCoreIntersection_of_odd`, `exists_conj_inf_eq_piCore_of_isHallPiSubgroup_of_odd`, `exists_conj_inf_eq_normalCore_of_isHallSubgroup_of_odd`, `exists_conj_inf_eq_fittingSubgroup_of_odd`, `isMaximal_exists_conj_inf_eq_normalCore_of_odd`, and `exists_conj_inf_eq_bot_of_coprime_fittingSubgroup_of_odd`). Every one of those declarations has a paired `[Group.IsSolvable G]` companion proved under standard Lean axioms alone, and none of the authors' original results (Theorems 1.1–1.2, Corollary 1.3, Theorems 1.4–1.5, Proposition 4.1, Remark 4.2, Lemmas 2.2, 2.4, 3.1–3.3, 4.3) depend on any megatheorem.

## Module Map

| Paper Section / Result | Lean Module | Key Declarations in `Papers.arxiv_2505_21222` |
|:--- |:--- |:--- |
| Conjectures A–C, Theorems 2.1, 2.5–2.8, Lemmas 2.2, 2.4, 2.9–2.10 | `Papers/arxiv_2505_21222/NilpotentIntersections.lean` | `coreSylowSynchronizationFor_quotient_hypercenter_iff`, `sylowSynchronizationFor_quotient_hypercenter_iff`, `semidirectProduct_centralizer_inr_eq_inf_conj`, `isMaximal_exists_conj_inf_eq_normalCore_of_odd`, `exists_conj_inf_eq_bot_of_coprime_fittingSubgroup_of_odd` |
| Theorem 1.1, Theorem 1.2, Corollary 1.3, Lemmas 3.1–3.3, sharpness witnesses | `Papers/arxiv_2505_21222/NormalizerCover.lean` | `Sylow.natCard_smul_eq_pair_of_normalizer_mul_eq_univ`, `Group.isPretransitive_distinctSylowProduct_of_natCard_eq_prime_pow_mul`, `Sylow.iUnion_normalizer_ne_univ`, `Sylow.exists_conj_inf_eq_pCore_of_index_pCore_le_prime` |
| Section 4.1, Theorem 1.4, Proposition 4.1, Remark 4.2 | `Papers/arxiv_2505_21222/SymmetricSync.lean` | `Equiv.Perm.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime`, `Equiv.Perm.exists_conjInterNeBotProb_sylow_two_le`, `exists_sylow_conjInter_eq_bot_sym_and_alt_of_large`, `Sylow.tendsto_goodElements_ratio_two_perm_fin_three_pi` |
| Section 4.2, Theorem 1.5, Lemma 4.3 | `Papers/arxiv_2505_21222/MetanilpotentSync.lean` | `exists_fitting_smul_inf_eq_bot_of_isHallSubgroup_fittingSubgroup_of_odd`, `Group.IsMetanilpotent.exists_mem_fittingSubgroup_smul_inf_eq_pCore_of_odd`, `Group.IsMetanilpotent.coreSylowSynchronizationFor_of_odd`, `Group.IsMetanilpotent.sylowSynchronizationFor_of_odd` |

Reusable group-theoretic background modules are organized under `PaperLib/GroupTheory/SylowIntersection/` (`Defs`, `NormalizerCover`, `BaerSuzukiZenkov`, `OddRegularOrbit`, `OddOrderHall`, `MazurovZenkov`, `CycleMarkov`, `WreathBound`, `SymmetricProb`).
