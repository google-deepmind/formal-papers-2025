# Minimal Solutions of Tropical Linear Differential Systems (`arXiv:2503.23703v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dima Grigoriev and Cristhian Garay López, *Minimal solutions of tropical linear differential systems* (`arXiv:2503.23703v1`).

## Source & Attribution

- **Title**: *Minimal solutions of tropical linear differential systems*
- **Author(s)**: Dima Grigoriev, Cristhian Garay López
- **Copyright**: Copyright © 2025 Dima Grigoriev, Cristhian Garay López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23703 (`arXiv:2503.23703v1`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2503_23703` under [`Papers/arxiv_2503_23703/`](Papers/arxiv_2503_23703/).
- **Canonical carriers**: Tropical arithmetic builds on `Mathlib.Algebra.Tropical.Basic` and `PaperLib.Algebra.Tropical.Semiring`, matroids use `Mathlib`'s `Matroid (Fin n)`, convex polyhedra use `TauCeti.IsConvexPolyhedron`, asymptotic bounds use `Mathlib`'s `=O[Filter.atTop]`, and $n = 2$ permutation inversion counts bridge to `Equiv.Perm.invCount` from `PaperLib.Combinatorics.Enumerative.Mahonian.Basic`.
- **Source discrepancies & sharp repairs**: Eight mathematical inaccuracies were identified in `arXiv:2503.23703v1`. Each is accompanied by compiling counterexamples on the genuine carriers (in `Errata.lean`, `ErrataSystems.lean`, and `UnivariateExistence.lean`) and proved sharp repairs; full details are recorded in [Formalization Notes](#formalization-notes). In particular:
  - Holonomicity of an $n \times n$ regular generic system (Proposition 4.1 (ii)) is proved unconditionally under `SysIsGeneric` alone (`isHolonomic_of_sysIsRegular_of_sysIsGeneric` in `LowerBound.lean`).
  - For $n \ge 3$, Theorem 5.1, Lemma 5.3, the combinatorial upper bound Eq. (63), and Theorem 6.5 fail under `SysIsGeneric` alone (refuted at $n = 3$ and $n = 4$ in `Errata.lean` and `ErrataSystems.lean`) and are proved under `SysIsStronglyGeneric` (Eq. (16) together with non-vanishing of alternating-path sums of all lengths $1 \le r < n$ connecting two low terms through $r$ distinct high variables and $r + 1$ distinct equations, generalizing the length-$1$ condition of Definition 4.3 at `main.tex:926–928` from $r = 1$ to all $1 \le r < n$ and coinciding with `SysIsGeneric` at $n = 2$).

## Module Map

| Module | Paper Sections | Key Declarations |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2503_23703/Defs.lean) | §2.1–2.2 | `IsBSemimodule`, `SubBSemimodule`, `minNonzero`, `upperClosureIn`, `subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower`, `TropVanishes`, `WeaklyVanishes`, `diffOp`, `setOrd`, `tropVal`, `TLDE1`, `TLDE`, `TLDESystem`, `IsSol1`, `IsSol`, `IsSysSol`, `IsHolonomic`, `sysSolSetSubBSemimodule` |
| [`LinearPolys.lean`](Papers/arxiv_2503_23703/LinearPolys.lean) | §2.2–§4 | `sysSolSet_eq_upperClosure_minSolSet`, `exists_two_monomials_of_mem_minSolSet`, `minSol_high_exp_unique`, `evalA1`, `evalA`, `IsInHyperplaneA1`, `IsInHyperplaneA`, `highPart`, `finPart`, `IsRegular1`, `IsRegular`, `SysIsRegular`, `SysIsGeneric`, `SysIsStronglyGeneric` |
| [`Univariate.lean`](Papers/arxiv_2503_23703/Univariate.lean) | §3.1 (Part 1) | `isHolonomic1_iff_not_isInHyperplaneA1`, `singSet1`, `highPart1_eq_of_mem_singSet1`, `configCell`, `isConvexPolyhedron_diffPolyhedronReal`, `isConvexPolyhedron_decreasingConeReal`, `finrank_affineSpan_configCell_canonicalConfig`, `isRegular1_iff_minSolSet1`, `ncard_minSolSet1_le_of_isRegular1`, `tropicalDiscriminant1` |
| [`UnivariateExistence.lean`](Papers/arxiv_2503_23703/UnivariateExistence.lean) | §3.1 (Part 2) | `minSolSet1_eq_empty_iff`, `no_two_elem_minSol1_iff_injOn`, `counterexample_existence_ii`, `example_k1_no_sol`, `example_k1_nonholonomic`, `example_k1_unique`, `example_zero_tlde1`, `IsSolInfty`, `mem_minSolSetInfty_cases`, `exists_sol_or_solInfty`, `mem_minSolSetInfty_singleton_of_all_singletons_k1` |
| [`Multivariate.lean`](Papers/arxiv_2503_23703/Multivariate.lean) | §3.2 | `finPart_finite`, `mem_finPart_support_pair`, `tldeMatroid`, `tldeMatroid_isCircuit_iff`, `tldeMatroid_isLoop_iff`, `highPart_eq`, `highPart_eq_iUnion_shiftSol_baseRep`, `isRegular_iff_finPart`, `tropicalDiscriminant` |
| [`PermutationInversion.lean`](Papers/arxiv_2503_23703/PermutationInversion.lean) | §6 (Part 1) | `minPreimage`, `IsFamilyInversion`, `rankPerm`, `restrictPerm`, `familyInvCount`, `familyInvCount_fin_two`, `maxFamilyInvCount`, `maxFamilyInvCount_two` |
| [`PermutationInversionBound.lean`](Papers/arxiv_2503_23703/PermutationInversionBound.lean) | §6 (Part 2) | `exists_delete_familyInvCount_le`, `familyInvCount_le_explicit`, `maxFamilyInvCount_le_explicit`, `exists_isBigO_maxFamilyInvCount_le`, `eventually_maxFamilyInvCount_lt_choose`, `familyInvCount_witness_fin2_fin3_fin4`, `familyInvCount_witness_fin3_r3`, `familyInvCount_witness_fin3_r4` |
| [`SystemStructure.lean`](Papers/arxiv_2503_23703/SystemStructure.lean) | §5 | `lowPart`, `lowFinset`, `activeHigh`, `activeLow`, `activeSlice`, `minSol_exists_two_active_monomials`, `NoAltCycle`, `card_edges_le_of_noAltCycle` |
| [`Systems.lean`](Papers/arxiv_2503_23703/Systems.lean) | §4 | `not_isHolonomic_of_lt`, `tropDet`, `TropDetWeaklyVanishes`, `SysSatisfiesLowerIneqs`, `exists_sys_regular_stronglyGeneric_lower`, `isSol_highCombine_iff_tropVanishes_of_isRegular`, `highLin_candidate_set_finite` |
| [`GeneralBounds.lean`](Papers/arxiv_2503_23703/GeneralBounds.lean) | §5 | `minSol_unique_extended`, `isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric`, `ncard_sysMinSolSet_le_sum_choose`, `ncard_sysMinSolSet_le_bound60` |
| [`LowerBound.lean`](Papers/arxiv_2503_23703/LowerBound.lean) | §4–§6 | `isHolonomic_of_sysIsRegular_of_sysIsGeneric`, `IsCyclicIndep`, `lowerSol_mem_sysMinSolSet`, `ncard_sysMinSolSet_ge_sum_cyclicIndep`, `exists_sys_lower_bound`, `ncard_sysMinSolSet_ge_three`, `ncard_sysMinSolSet_ge_three_real` |
| [`TwoByTwo.lean`](Papers/arxiv_2503_23703/TwoByTwo.lean) | §4.1 | `twoByTwoDet`, `minSol_twoByTwo_unique`, `rigidity_typeU`, `rigidity_typeUV_or_UU`, `rigidity_match_slice`, `rigidity_match_slice_v`, `ncard_sysMinSolSet_twoByTwo_le` |
| [`TwoByTwoConstruction.lean`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean) | §4.2 | `evalA1_eq_add_of_step_ge`, `evalA1_strictMono_of_step_ge`, `evalA1_eq_coeff_of_step_le_one`, `evalA1_strictAnti_of_step_lt`, `SysSatisfiesStrictTwoByTwoIneqs`, `twoByTwo_construction`, `ncard_sysMinSolSet_eq_of_twoByTwoIneqs`, `exists_twoByTwo_ncard_eq`, `max_ncard_sysMinSolSet_twoByTwo` |
| [`ImprovedUpperBound.lean`](Papers/arxiv_2503_23703/ImprovedUpperBound.lean) | §6 | `sysRankPerm`, `isFamilyInversion_sysRankPerm_of_card_low_eq`, `ncard_sysMinSolSet_le_improved`, `exists_isBigO_ncard_sysMinSolSet_le`, `eventually_improved_bound_lt_choose`, `ncard_sysMinSolSet_three_le_explicit`, `exists_isBigO_ncard_sysMinSolSet_three_le` |
| [`Errata.lean`](Papers/arxiv_2503_23703/Errata.lean) | Discrepancies (§2–§5) | `counterexample_prop_eq_sum`, `counterexample_def_reg_n1`, `counterexample_lemma_infty_ii`, `counterexample_cor_infty_ii`, `counterexample_prop_Preg_n_gt_1`, `counterexample_thm_construction_regularity`, `counterexample_unique_extended_n3`, `counterexample_unique_extended_nonunique` |
| [`ErrataSystems.lean`](Papers/arxiv_2503_23703/ErrataSystems.lean) | Discrepancies (§5–§6) | `counterexample_thm_lower_generic`, `counterexample_rem_lower_bound_card`, `counterexample_upper_bounds_unbounded`, `counterexample_bound60_generic`, `counterexample_upper_improved_generic` |

## Paper-to-Lean Cross-Reference

- **§2.1–2.2 ($\mathbb{B}$-semimodules, tropical vanishing, TLDEs)**:
  - Proposition 2.4 (repaired): `subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower` (`Defs.lean`); counterexample `counterexample_prop_eq_sum` (`Errata.lean`).
  - Remark 2.7, Proposition 2.8, & Remark 2.9: `tropVanishes_iff_forall_inf_erase_eq`, `sysSolSetSubBSemimodule` (`Defs.lean`); `sysSolSet_eq_upperClosure_minSolSet` (`LinearPolys.lean`).
- **§3 (Single TLDE generalities & §3.1 Univariate TLDEs, $n = 1$)**:
  - Lemma 3.2 & Proposition 3.3: `exists_two_monomials_of_mem_minSolSet`, `minSol_same_var_lt_order`, `minSol_high_exp_unique` (`LinearPolys.lean`).
  - Proposition 3.6: `isHolonomic1_iff_not_isInHyperplaneA1` (`Univariate.lean`).
  - Remark 3.7 & Theorem 3.8: `highPart1_eq_of_mem_singSet1`, `mem_finPart1_cases`, `iUnion_configCell_eq_compl_singSet1` (`Univariate.lean`).
  - Theorem 3.9: `isConvexPolyhedron_diffPolyhedronReal`, `isConvexPolyhedron_decreasingConeReal`, `finrank_affineSpan_decreasingConeReal`, `finrank_affineSpan_configCell_canonicalConfig` (`Univariate.lean`).
  - Examples 3.10–3.11: `example_k1_no_sol`, `example_k1_nonholonomic`, `example_k1_unique`, `example_zero_tlde1` (`UnivariateExistence.lean`).
  - Definition 3.12, Proposition 3.13 (repaired), & Remark 3.14: `IsRegular1` (`LinearPolys.lean`), `isRegular1_iff_minSolSet1`, `not_isRegular1_iff_mem_tropicalDiscriminant1` (`Univariate.lean`); counterexample `counterexample_def_reg_n1` (`Errata.lean`).
  - Theorem 3.16 ((i) & repaired (ii)): `minSolSet1_eq_empty_iff`, `no_two_elem_minSol1_iff_injOn`, `no_two_elem_minSol1_of_le_sub`, `counterexample_existence_ii` (`UnivariateExistence.lean`).
  - Lemma 3.18 (repaired) & Corollary 3.19 (repaired): `mem_minSolSetInfty_singleton_iff`, `mem_minSolSetInfty_pair_iff`, `exists_sol_or_solInfty`, `mem_minSolSetInfty_singleton_of_all_singletons_k1` (`UnivariateExistence.lean`); counterexamples `counterexample_lemma_infty_ii`, `counterexample_cor_infty_ii` (`Errata.lean`).
- **§3.2 (Multivariate single TLDE, $n > 1$)**:
  - Theorem 3.21: `finPart_finite`, `mem_finPart_support_singleton_iff`, `mem_finPart_support_pair` (`Multivariate.lean`).
  - Theorem 3.22 & Corollary 3.25: `highPartOrd_elimination`, `tldeMatroid`, `tldeMatroid_isCircuit_iff`, `tldeMatroid_isLoop_iff` (`Multivariate.lean`).
  - Theorem 3.26 & Corollary 3.27: `highPart_eq`, `existsUnique_shiftSol_baseRep_of_mem_highPart`, `highPart_eq_iUnion_shiftSol_baseRep` (`Multivariate.lean`).
  - Proposition 3.29 (repaired) & Remark 3.30: `isRegular_iff_finPart`, `not_isRegular_iff_mem_tropicalDiscriminant` (`Multivariate.lean`); counterexample `counterexample_prop_Preg_n_gt_1` (`Errata.lean`).
- **§4 (Systems of TLDEs and $2 \times 2$ bounds)**:
  - Proposition 4.1: (i) `not_isHolonomic_of_lt` (`Systems.lean`); (ii) `isHolonomic_of_sysIsRegular_of_sysIsGeneric` (`LowerBound.lean`, under `SysIsGeneric` alone).
  - Remark 4.2, Eq. (15) (high-variable linear reduction): `isSol_highCombine_iff_tropVanishes_of_isRegular`, `highLin_candidate_set_finite` (`Systems.lean`).
  - Lemma 4.6, Lemma 4.7, & Theorem 4.8: `minSol_twoByTwo_unique`, `rigidity_typeU`, `rigidity_typeUV_or_UU`, `rigidity_match_slice`, `rigidity_match_slice_v`, `ncard_sysMinSolSet_twoByTwo_le` (`TwoByTwo.lean`).
  - Remark 4.9, Theorem 4.10 (repaired), & Corollary 4.11: `evalA1_strictMono_of_step_ge`, `evalA1_strictAnti_of_step_lt`, `twoByTwo_construction`, `ncard_sysMinSolSet_eq_of_twoByTwoIneqs`, `exists_twoByTwo_ncard_eq`, `max_ncard_sysMinSolSet_twoByTwo` (`TwoByTwoConstruction.lean`); counterexample `counterexample_thm_construction_regularity` (`Errata.lean`).
- **§5 (Lower and upper bounds for general $n$)**:
  - Theorem 5.1 (repaired) & Remark 5.2 (repaired): `ncard_sysMinSolSet_ge_sum_cyclicIndep`, `lowerSol_sum_ncard_eq_two_mul`, `lowerSol_sum_activeSlice_ncard`, `exists_sys_lower_bound` (`LowerBound.lean`); witness construction `exists_sys_regular_stronglyGeneric_lower` (`Systems.lean`); counterexamples `counterexample_thm_lower_generic`, `counterexample_rem_lower_bound_card` (`ErrataSystems.lean`).
  - Lemma 5.3 (repaired) & bound Eq. (63) (repaired): `minSol_unique_extended`, `ncard_sysMinSolSet_le_bound60` (`GeneralBounds.lean`); counterexamples `counterexample_unique_extended_n3`, `counterexample_unique_extended_nonunique` (`Errata.lean`), `counterexample_upper_bounds_unbounded`, `counterexample_bound60_generic` (`ErrataSystems.lean`).
- **§6 (Family permutation inversions and improved upper bound)**:
  - Definition 6.1 & Lemma 6.4: `IsFamilyInversion`, `familyInvCount`, `maxFamilyInvCount` (`PermutationInversion.lean`); `exists_delete_familyInvCount_le` (`PermutationInversionBound.lean`).
  - Theorem 6.2 & Remark 6.3: `familyInvCount_le_explicit`, `maxFamilyInvCount_le_explicit`, `exists_isBigO_maxFamilyInvCount_le` (`PermutationInversionBound.lean`).
  - Theorem 6.5 (repaired) & Remark 6.6 (i)–(ii): `ncard_sysMinSolSet_le_improved`, `exists_isBigO_ncard_sysMinSolSet_le`, `eventually_improved_bound_lt_choose`, `ncard_sysMinSolSet_three_le_explicit`, `exists_isBigO_ncard_sysMinSolSet_three_le` (`ImprovedUpperBound.lean`); $n = 3$ lower bound `ncard_sysMinSolSet_ge_three_real` (`LowerBound.lean`); counterexamples `counterexample_upper_bounds_unbounded`, `counterexample_upper_improved_generic` (`ErrataSystems.lean`).

## Formalization Notes

The following eight mathematical inaccuracies were identified in the compiled LaTeX source of Dima Grigoriev and Cristhian Garay López, *Minimal solutions of tropical linear differential systems* (`arXiv:2503.23703v1`, `main.tex`), followed by minor convention clarifications. Each entry below cites the exact compiled number and line range in `main.tex`, records the compiling Lean 4 counterexample(s) proved on the genuine carriers under all standing assumptions, and states the sharp repaired theorem formalized in `Papers.arxiv_2503_23703`.

---

### 1. Generation of arbitrary $\mathbb{B}$-subsemimodules (Proposition 2.4, `main.tex:275–283`)

- **Compiled statement**: Every $\mathbb{B}$-subsemimodule $M \subseteq \mathcal{P}(\mathbb{Z}_{\ge 0})^n$ is generated by its minimal nonzero elements $\mu(M)$ via $M = \langle \mu(M) \rangle^\uparrow \cup \{\emptyset\}$.
- **Why it fails**: The product poset $(\mathcal{P}(\mathbb{Z}_{\ge 0})^n, \subseteq)$ is not well-founded; an arbitrary $\mathbb{B}$-subsemimodule can contain infinite strictly descending chains of nonzero elements and have $\mu(M) = \emptyset$.
- **Counterexample**: [`counterexample_prop_eq_sum`](Papers/arxiv_2503_23703/Errata.lean) exhibits the $\mathbb{B}$-subsemimodule
  $$M = \{\emptyset\} \cup \{ \{m \in \mathbb{N} \mid m \ge r\} \mid r \in \mathbb{N} \} \subseteq \mathcal{P}(\mathbb{N})^1,$$
  which is nontrivial ($M \neq \{\bot\}$) yet satisfies $\mu(M) = \emptyset$, so $M \neq \langle \mu(M) \rangle^\uparrow \cup \{\bot\}$.
- **Sharp repair**: Requiring every nonzero element of $M$ to dominate a finite nonzero element of $M$ (which holds for every TLDE system solution set $\mathrm{Sol}(\Sigma)$ by `exists_finite_sysSol_le` in `LinearPolys.lean`) restores the identity. Proved in [`subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower`](Papers/arxiv_2503_23703/Defs.lean) and applied to TLDE systems in [`sysSolSet_eq_upperClosure_minSolSet`](Papers/arxiv_2503_23703/LinearPolys.lean).

---

### 2. Intersection vs. union in univariate regularity (Definition 3.12 and Proposition 3.13, `main.tex:569–589`)

- **Compiled statement**: A univariate TLDE $P$ of order $k$ is defined to be regular when $P \notin \bigcap_{j=0}^k V(A_j)$, and Proposition 3.13 asserts this is equivalent to every minimal solution of $P$ having cardinality $2$ (with $P$ holonomic and $|\mu(\mathrm{Sol}(P))| \le k$).
- **Why it fails**: Because $A_0(P) = a_0$ is a single term (no tie is possible), $V(A_0) = \emptyset$, so the literal intersection $\bigcap_{j=0}^k V(A_j)$ is always empty. Under the literal definition, every univariate TLDE would be regular—including non-holonomic equations and equations with singleton minimal solutions.
- **Counterexample**: [`counterexample_def_reg_n1`](Papers/arxiv_2503_23703/Errata.lean) constructs the order-$1$ univariate TLDE $P = (0, 1)$, for which $P \notin \bigcap_{j=0}^1 V(A_j)$ holds vacuously, yet $P \in V(A_1)$, $\{1\} \in \mu(\mathrm{Sol}(P))$ is a singleton minimal solution, and $P$ is not holonomic.
- **Sharp repair**: Replace $\bigcap_{j=0}^k V(A_j)$ with the union $\bigcup_{j=0}^k V(A_j)$ (so $P$ is regular iff $P \notin V(A_j)$ for all $0 \le j \le k$, matching the multivariate definition and Remark 3.14). Proved in [`IsRegular1`](Papers/arxiv_2503_23703/LinearPolys.lean) and [`isRegular1_iff_minSolSet1`](Papers/arxiv_2503_23703/Univariate.lean).

---

### 3. Characterization of univariate equations without two-element minimal solutions (Theorem 3.16 (ii), `main.tex:624–630`)

- **Compiled statement**: A univariate TLDE $P$ of order $k \ge 1$ has no two-element minimal tropical solutions if and only if $a_i - i \ge a_0$ for all $1 \le i \le k$.
- **Why it fails**: The reverse direction holds, but for $k \ge 2$ the forward direction is false: $P$ can have no two-element minimal solutions while $a_i - i < a_0$ for some $i \ge 2$, provided $j \mapsto A_j(P)$ is injective on the non-singleton indices $\{j \in \mathbb{N} \mid P \notin V(A_j)\}$ (for example when intermediate indices $1 \le j < k$ lie in $V(A_j)$ so they yield singleton minimal solutions instead of pairing with larger indices).
- **Counterexample**: [`counterexample_existence_ii`](Papers/arxiv_2503_23703/UnivariateExistence.lean) exhibits the order-$2$ TLDE $P = (0, 1, 1)$, which is holonomic with unique minimal solution $\{1\}$ (since $A_0 = 0, A_1 = 1, A_2 = 1$ with $P \in V(A_1)$ and $P \notin V(A_2)$, and $A_j = j - 1$ with $P \notin V(A_j)$ for all $j \ge 2$), so it has no two-element minimal solutions, yet $a_2 - 2 = -1 < 0 = a_0$.
- **Sharp repair**: For general $k \ge 1$, absence of two-element minimal solutions is equivalent to injectivity of $j \mapsto A_j(P)$ on $\{j \in \mathbb{N} \mid P \notin V(A_j)\}$ ([`no_two_elem_minSol1_iff_injOn`](Papers/arxiv_2503_23703/UnivariateExistence.lean)), with sufficiency of $a_i - i \ge a_0$ proved in [`no_two_elem_minSol1_of_le_sub`](Papers/arxiv_2503_23703/UnivariateExistence.lean) and exact equivalence recovered for $k = 1$ in [`no_two_elem_minSol1_iff_of_k1`](Papers/arxiv_2503_23703/UnivariateExistence.lean).

---

### 4. Minimal solutions at $\infty$ and its corollary (Lemma 3.18 (ii) and Corollary 3.19 (ii), `main.tex:662–687`)

- **Compiled statement**:
  - Lemma 3.18 (ii): $\{0, -r\}$ is a minimal solution at $\infty$ iff $1 \le r := \max_{0 \le i \le k} (a_i - i) - a_0$.
  - Corollary 3.19 (ii): If every minimal solution of $P$ at $0$ is a singleton, then $P$ has a minimal solution at $\infty$ of the form $\{-r\}$ for every $r \ge 1$.
- **Why they fail**:
  - For Lemma 3.18 (ii), when $r = \max_{0 \le i \le k} (a_i - i) - a_0 \ge 1$ and the maximum $\max_{0 \le i \le k} (a_i - i)$ is attained at least twice, $\{-r\}$ is already a solution at $\infty$ strictly contained in $\{0, -r\}$, so $\{0, -r\}$ is not minimal.
  - For Corollary 3.19 (ii), the proof in `main.tex:685` both relies on the false forward direction of Theorem 3.16 (ii) and confuses attaining the *minimum* of $a_i - i$ twice ($a_i - i = a_0$ for some $i \ge 1$ with $a_j - j \ge a_0$ for all $j$) with attaining the *maximum* $\max_{0 \le i \le k} (a_i - i)$ twice (which Lemma 3.18 (i) requires). For $k \ge 2$, an equation can have $a_0 = a_1 - 1 < a_2 - 2$, so all minimal solutions at $0$ are singletons while $\max_i (a_i - i)$ is attained uniquely at $i = 2$, yielding no singleton solutions $\{-r\}$ at $\infty$. Even for $k = 1$, non-emptiness of $\mu(\mathrm{Sol}(P))$ is required: if $\mu(\mathrm{Sol}(P)) = \emptyset$ (e.g. $P = (0, 2)$), then the singleton hypothesis holds vacuously while $\max_i (a_i - i) = 1$ is attained uniquely at $i = 1$.
- **Counterexamples**:
  - [`counterexample_lemma_infty_ii`](Papers/arxiv_2503_23703/Errata.lean) uses $k = 2$, $a = (0, 3, 4)$: $\max_i (a_i - i) = 2$ is attained at $i = 1, 2$ so $r = 2 \ge 1$, but $\{-2\}$ is already a solution at $\infty$, hence $\{0, -2\}$ is not minimal.
  - [`counterexample_cor_infty_ii`](Papers/arxiv_2503_23703/Errata.lean) uses $k = 2$, $a = (0, 1, 5)$: here $A_1(P) = 1$ and $A_2(P) = \min(2, 2, 5) = 2$ have ties so $P \in V(A_j)$ for all $j \ge 1$ and the minimal solutions at $0$ are all singletons (namely $\{j\}$ for every $j \ge 1$), yet $\max_i (a_i - i) = 3$ is attained uniquely at $i = 2$, so no $\{-r\}$ ($r \ge 1$) is a solution at $\infty$.
- **Sharp repairs**:
  - Lemma 3.18 (ii) holds iff $r = \max_{0 \le i \le k} (a_i - i) - a_0 \ge 1$ **and** the maximum $\max_{0 \le i \le k} (a_i - i)$ is attained uniquely ([`mem_minSolSetInfty_pair_iff`](Papers/arxiv_2503_23703/UnivariateExistence.lean)).
  - Corollary 3.19 (i) holds unconditionally ([`exists_sol_or_solInfty`](Papers/arxiv_2503_23703/UnivariateExistence.lean)). Corollary 3.19 (ii) holds for order $k = 1$ under the non-vacuity guard `(minSolSet1 P).Nonempty` ([`mem_minSolSetInfty_singleton_of_all_singletons_k1`](Papers/arxiv_2503_23703/UnivariateExistence.lean)), and for general $k \ge 1$ the exact necessary and sufficient condition for $\{-r\} \in \mu(\mathrm{Sol}_\infty(P))$ is `IsMaxShiftAttainedTwice P` ([`mem_minSolSetInfty_singleton_iff`](Papers/arxiv_2503_23703/UnivariateExistence.lean)).

---

### 5. Characterization of multivariate regularity via the finite part (Proposition 3.29, `main.tex:843–854`)

- **Compiled statement**: For $n > 1$, a TLDE $P = \bigoplus_{j=1}^n P_j(u_j)$ is regular iff every minimal solution $S \in F(P)$ in the finite part has cardinality $2$ (with one low exponent $< k_i$ and one high exponent $\ge k_j$).
- **Why it fails**: The condition on $F(P)$ rules out $P_j \in V(A_l)$ for $0 \le l < k_j$ (which produce singleton minimal solutions in $F(P)$) and rules out ties among distinct low $A_{l, j}(P)$, but it does not rule out $P_j \in V(A_{k_j})$, which produces loop singletons $\{q\}$ ($q \ge k_j$) lying in the high part $\mathcal{C}_{\mathbb{Z}_{\ge 0}}(P)$ rather than in $F(P)$.
- **Counterexample**: [`counterexample_prop_Preg_n_gt_1`](Papers/arxiv_2503_23703/Errata.lean) constructs $n = 2$, $\mathbf{k} = (1, 1)$, $P_1 = (0, 1)$, $P_2 = (2, 1)$: here $F(P)$ is nonempty (witnessed by `singleSol 1 0 ⊔ singleSol 1 2 ∈ finPart P`) and every $S \in F(P)$ has the required two-element form (one low exponent and one high exponent), yet $P_1 \in V(A_1)$, so $0 \in L(P)$ is a loop of $M(P)$ and $P$ is not regular.
- **Sharp repair**: $P$ is regular iff every $S \in F(P)$ has the required two-element form **and** the loop set $L(P) = \{j \mid P_j \in V(A_{k_j})\}$ is empty. Proved in [`isRegular_iff_finPart`](Papers/arxiv_2503_23703/Multivariate.lean).

---

### 6. Weak vs. strict step inequalities in the $2 \times 2$ construction (Theorem 4.10, `main.tex:1168–1186`)

- **Compiled statement**: Any generic $2 \times 2$ system of orders $(k_1, k_2)$ satisfying the six weak inequalities (50)–(54)—in particular $a_{i+1, u, 1} \ge a_{i, u, 1} + 1$ for $0 \le i < k_1$ in Eq. (50) and $a_{i+1, v, 2} \ge a_{i, v, 2} + 1$ for $0 \le i < k_2$ in Eq. (53)—is regular and admits the minimal solution families of Theorem 4.10 (totaling $\frac{(k_1 + k_2)(k_1 + k_2 + 1)}{2}$ in Corollary 4.11).
- **Why it fails**: Equality $a_{1, u, 1} = a_{0, u, 1} + 1$ in Eq. (50) forces $a_{1, u, 1} - 1 = a_{0, u, 1}$, so the minimum in $A_{1, u, 1}$ is attained twice (at $i = 0$ and $i = 1$), placing $P_{1, u} \in V(A_1)$ and violating regularity.
- **Counterexample**: [`counterexample_thm_construction_regularity`](Papers/arxiv_2503_23703/Errata.lean) exhibits a $2 \times 2$ system with $(k_1, k_2) = (1, 1)$ that is generic and satisfies all six weak inequalities (50)–(54), yet fails `SysIsRegular` because $a_{1, u, 1} = a_{0, u, 1} + 1$.
- **Sharp repair**: Strengthening the step inequalities (50) and (53) to strict inequalities $a_{i+1, u, 1} > a_{i, u, 1} + 1$ and $a_{i+1, v, 2} > a_{i, v, 2} + 1$ (`SysSatisfiesStrictTwoByTwoIneqs`) implies regularity ([`sysIsRegular_of_strictTwoByTwoIneqs`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean)), and the construction and exact count $\frac{(k_1 + k_2)(k_1 + k_2 + 1)}{2}$ hold for any regular generic system satisfying the weak inequalities (50)–(54) ([`twoByTwo_construction`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean), [`ncard_sysMinSolSet_eq_of_twoByTwoIneqs`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean)). Explicit regular generic witnesses exist for all $k_1, k_2 \in \mathbb{N}$ ([`exists_twoByTwo_ncard_eq`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean)), preserving Corollary 4.11 unconditionally ([`max_ncard_sysMinSolSet_twoByTwo`](Papers/arxiv_2503_23703/TwoByTwoConstruction.lean)).

---

### 7. Insufficient genericity hypothesis for $n \ge 3$ (Theorem 5.1, Lemma 5.3, Eq. (63), and Theorem 6.5, `main.tex:1230–1299, 1367–1371`)

- **Compiled statement**: For an $n \times n$ regular system that is generic in the sense of Definition 4.3—meaning Eq. (16) the $n!$ full-permutation sums $\sum_l A_{k_{\sigma(l)}, \sigma(l), l}$ are pairwise distinct and (`main.tex:926–928`) the length-$1$ differences $A_{k_j, j, l_1} - A_{\alpha, j_1, l_1}$ and $A_{k_j, j, l_2} - A_{\beta, j_2, l_2}$ are distinct for $l_1 \neq l_2$:
  1. Theorem 5.1 asserts that if $\Sigma$ also satisfies the cyclic inequalities (58)–(61), then every cyclic independent set $P$ and valid low indices yield a minimal solution of the form (62).
  2. Lemma 5.3 asserts that every minimal solution $(S_{u_1}, \dots, S_{u_n})$ contains a unique high exponent $q_j \ge k_j$ in **every** coordinate $1 \le j \le n$, satisfies $\sum_j |S_{u_j}| \le 2n$, and has its active slices $S_{u_j, l}$ uniquely determined by its low part $(S_{u_j} \cap \{0, \dots, k_j - 1\})_j$.
  3. Relying on Lemma 5.3, Eq. (63) and Theorem 6.5 bound $|\mu(\mathrm{Sol}(\Sigma))|$ solely in terms of $(k_1, \dots, k_n)$.
- **Why they fail**: `SysIsGeneric` rules out vanishing alternating paths only of length $r = 1$ (`main.tex:926–928`); for $n \ge 3$, it does **not** prevent a vanishing alternating-path sum of length $2 \le r < n$ connecting two low terms through $r$ distinct high variables and $r + 1$ distinct equations:
  $$(A_{\alpha, j_{\mathrm{start}}, l_0} - A_{\beta, j_{\mathrm{end}}, l_r}) + \sum_{t=0}^{r-1} \bigl(A_{k_{j_t}, j_t, l_{t+1}} - A_{k_{j_t}, j_t, l_t}\bigr) = 0.$$
  As a result:
  - At $n = 3$, a length-$2$ alternating-path coincidence allows a minimal solution supported only on coordinates $\{0, 1\}$ with $S_2 = \emptyset$ (refuting Lemma 5.3's high-exponent existence) and even within a system satisfying all inequalities (58)–(61) produces a strictly smaller nonzero sub-solution $(\emptyset, \{45\}, \{0, 31\})$ inside every candidate of configuration $(\{0, q_0\}, \{q_1\}, \{0, q_2\})$ for $P = \{2\}$ (refuting Theorem 5.1).
  - At $n = 4$, a length-$2$ alternating-path coincidence on equations $0, 1, 2$ decouples variables $2, 3$ in equation $3$ so that a one-parameter family of distinct minimal solutions $S(t) = (\{0, 31\}, \{32\}, \{t + 1\}, \{t + 2\})$ shares the exact same low part and grows without bound as the integer coefficient gap grows, refuting both uniqueness in Lemma 5.3 and any upper bound depending only on $(n, \mathbf{k})$—in particular both Eq. (63) and Theorem 6.5.
- **Counterexamples**:
  - [`counterexample_unique_extended_n3`](Papers/arxiv_2503_23703/Errata.lean): regular, generic $3 \times 3$ system with $\mathbf{k} = (1, 1, 1)$ having a minimal solution $S$ with $S(2) = \emptyset$.
  - [`counterexample_unique_extended_nonunique`](Papers/arxiv_2503_23703/Errata.lean): regular, generic $4 \times 4$ system with $\mathbf{k} = (1, 1, 1, 1)$ having two distinct minimal solutions $S_1 \neq S_2$ with identical low parts and distinct active slices.
  - [`counterexample_thm_lower_generic`](Papers/arxiv_2503_23703/ErrataSystems.lean): regular, generic $3 \times 3$ system with $\mathbf{k} = (1, 1, 1)$ satisfying all cyclic inequalities `SysSatisfiesLowerIneqs` (58)–(61) for which no tuple $(\{0, q_0\}, \{q_1\}, \{0, q_2\})$ ($q_0, q_1, q_2 \ge 1$) is a minimal solution.
  - [`counterexample_upper_bounds_unbounded`](Papers/arxiv_2503_23703/ErrataSystems.lean), [`counterexample_bound60_generic`](Papers/arxiv_2503_23703/ErrataSystems.lean), and [`counterexample_upper_improved_generic`](Papers/arxiv_2503_23703/ErrataSystems.lean): for every $N \in \mathbb{N}$ (and every $C \in \mathbb{R}$), there is a regular, generic $4 \times 4$ system of order $(1, 1, 1, 1)$ with $|\mu(\mathrm{Sol}(\Sigma))| \ge N$ (in particular $> 70 = \binom{8}{4}$, refuting Eq. (63), and $> C$, refuting Theorem 6.5).
- **Sharp repair**:
  - Holonomicity itself (Proposition 4.1 (ii)) does **not** require strengthening genericity and is proved under `SysIsGeneric` alone in [`isHolonomic_of_sysIsRegular_of_sysIsGeneric`](Papers/arxiv_2503_23703/LowerBound.lean).
  - For Theorem 5.1, Lemma 5.3, Eq. (63), and Theorem 6.5, strengthening genericity to `SysIsStronglyGeneric` (Eq. (16) together with non-vanishing of alternating-path sums of every length $1 \le r < n$ connecting two low terms through $r$ distinct high variables and $r + 1$ distinct equations—which coincides with `SysIsGeneric` for $n = 2$ by [`sysIsStronglyGeneric_iff_sysIsGeneric_two`](Papers/arxiv_2503_23703/LinearPolys.lean) and holds for the lower-bound witnesses constructed in [`exists_sys_regular_stronglyGeneric_lower`](Papers/arxiv_2503_23703/Systems.lean)) makes all four results true. Proved in [`lowerSol_mem_sysMinSolSet`](Papers/arxiv_2503_23703/LowerBound.lean), [`ncard_sysMinSolSet_ge_sum_cyclicIndep`](Papers/arxiv_2503_23703/LowerBound.lean), [`minSol_unique_extended`](Papers/arxiv_2503_23703/GeneralBounds.lean), [`ncard_sysMinSolSet_le_bound60`](Papers/arxiv_2503_23703/GeneralBounds.lean), [`ncard_sysMinSolSet_le_improved`](Papers/arxiv_2503_23703/ImprovedUpperBound.lean), and [`exists_isBigO_ncard_sysMinSolSet_le`](Papers/arxiv_2503_23703/ImprovedUpperBound.lean).

---

### 8. Cardinality identity in the general lower-bound remark (Remark 5.2, `main.tex:1252–1255`)

- **Compiled statement**: For every minimal solution $(S_{u_1}, \dots, S_{u_n})$ produced by Theorem 5.1 (with $0 \le i_{j1} \le i_{j2} < k_{p_j}$ for $p_j \in P$), Remark 5.2 asserts $|S_{u_1}| + \cdots + |S_{u_n}| = 2n$.
- **Why it fails**: In `main.tex:959`, elements belonging to $S_{u_j, 1} \cap S_{u_j, 2}$ are counted with multiplicity $2$; under literal set cardinality, when $i_{j1} = i_{j2}$ for some $p_j \in P$, the two low exponents in $S_{u_{p_j}} = \{i_{j1}, i_{j2}, q_{p_j}\}$ coincide, so $|S_{u_{p_j}}| = 2$ rather than $3$, reducing $\sum_{j=1}^n |S_{u_j}|$ by one for each such coordinate.
- **Counterexample**: [`counterexample_rem_lower_bound_card`](Papers/arxiv_2503_23703/ErrataSystems.lean) uses a regular strongly-generic lower-bound $3 \times 3$ system of order $\mathbf{k} = (1, 1, 1)$ with $P = \{0\}$ and $i_1 = i_2 = 0$: the resulting `lowerSol` is a minimal solution, yet $\sum_{j=0}^2 |S_j| = 2 + 2 + 1 = 5 \neq 6 = 2 \cdot 3$.
- **Sharp repair**: Under the active-slice multiplicity convention of `main.tex:959`, the sum of active-slice cardinalities equals $2n$ for all $i_{j1} \le i_{j2}$ ([`lowerSol_sum_activeSlice_ncard`](Papers/arxiv_2503_23703/LowerBound.lean)). As literal set cardinalities, assuming $i_{j1} < i_{j2}$ for every $p_j \in P$ yields $\sum_{j=1}^n |S_{u_j}| = 2n$ verbatim ([`lowerSol_sum_ncard_eq_two_mul`](Papers/arxiv_2503_23703/LowerBound.lean)), and the counting lower bound of Remark 5.2 holds unconditionally ([`ncard_sysMinSolSet_ge_sum_cyclicIndep`](Papers/arxiv_2503_23703/LowerBound.lean), [`exists_sys_lower_bound`](Papers/arxiv_2503_23703/LowerBound.lean)).

---

### 9. Minor conventions and structural notes

- **Polyhedral decomposition (Theorem 3.9, `main.tex:532–547`)**: [`configCell_eq_iUnion_diffPolyhedron`](Papers/arxiv_2503_23703/Univariate.lean) expresses each configuration cell $U_C$ as the integer trace of a finite union of `TauCeti.IsConvexPolyhedron` difference-constraint polyhedra (`diffPolyhedronReal`) rather than packaging an ambient polyhedral-complex structure.
- **Positive-order standing convention**: The paper assumes positive differential orders $k \in \mathbb{Z}_{>0}$ (`main.tex:93`), which is explicit in existence witnesses (`exists_sol_or_solInfty`, `exists_sys_regular_stronglyGeneric`, `exists_sys_regular_stronglyGeneric_lower`, `exists_sys_lower_bound`, `exists_sys_three_lower_bound`). Structural and counting theorems (`not_isHolonomic_of_lt`, `lowerSol_sum_ncard_eq_two_mul`, `ncard_sysMinSolSet_ge_three`, `ncard_sysMinSolSet_three_le_explicit`) hold for all `k : Fin n → ℕ` without needing an extra positivity guard.
