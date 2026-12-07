# Line-Parallelisms of $\mathrm{PG}(n, 2)$ from Preparata-Like Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philipp Heering and Vladislav Taranchuk, *Line-parallelisms of
$\mathrm{PG}(n, 2)$ from Preparata-like codes* (`arXiv:2508.19901`), formalized inside
`namespace Papers.arxiv_2508_19901` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses.

## Formalization Notes

Notes on boundary hypotheses and quantifier guards in `Parallelisms_Vlad_Philipp.tex`
(`arXiv:2508.19901`, Philipp Heering and Vladislav Taranchuk, *Line-parallelisms of
$\mathrm{PG}(n, 2)$ from Preparata-like codes*), together with the verified counterexamples and
amended theorems in `namespace Papers.arxiv_2508_19901`.

### 1. Degree bound $n > 1$ in Proposition 1.5 (`Parallelisms_Vlad_Philipp.tex:245–247`, `arXiv:2508.19901`)

- **Source statement**: Proposition 1.5 in Section 1.4 (lines 245–247) states for a function $f$
  over $\mathbb{F}_{2^n}$ that *"The code $P_f$ is a Preparata-like code if and only if $f$ is
  crooked."*
- **Note**: At $n = 1$ ($\mathbb{F}_2$), the identity map $\mathrm{id}: \mathbb{F}_2 \to
  \mathbb{F}_2$ satisfies all three conditions of Definition 1.2 (`\label{crookedfunction}`,
  lines 203–211: $\mathrm{id}(0) = 0$, the four-point condition is vacuous since $|\mathbb{F}_2| = 2 < 3$,
  and for $a = 1$ every directional-derivative sum equals $1 + 1 + 1 = 1 \neq 0$). However, the
  resulting code $P_{\mathrm{id}}$ of length $2^{1 + 1} - 1 = 3$ has cardinality
  $2^{2^2 - 2 \cdot 2} = 1$ ($P_{\mathrm{id}} = \{0\}$), so it contains no distinct pair of
  codewords at Hamming distance $5$.
- **Counterexample**:
  `Papers.arxiv_2508_19901.crookedCode_id_zmodTwo_eq_singleton_zero`,
  `Papers.arxiv_2508_19901.not_isPreparataLikeCode_crookedCode_id_zmodTwo`, and
  `Papers.arxiv_2508_19901.not_isPreparataLikeCode_crookedCode_id_zmodTwo_canonical` in
  [`CrookedPreparataCode.lean`](Papers/arxiv_2508_19901/CrookedPreparataCode.lean).
- **Amended statements**:
  - `Papers.arxiv_2508_19901.isCrooked_of_isPreparataLikeCode_crookedCode` proves the forward
    implication unconditionally for all $n \ge 0$ (since $P_f$ being Preparata-like of length
    $2^{n + 1} - 1$ automatically forces $n + 1 \ge 3$, i.e. $n > 1$).
  - `Papers.arxiv_2508_19901.isPreparataLikeCode_crookedCode_iff` proves the full biconditional
    under the nontrivial-degree hypothesis `1 < n`.

### 2. Constant-shift normalization $f(0) = 0$ and $x \neq 0$ guard in the Section 6 characterizations (`Parallelisms_Vlad_Philipp.tex:807, 811–815`, `arXiv:2508.19901`)

- **Source statements**: Section 6 (line 807 and the numbered equivalence list on lines 811–815)
  states that for a function $f$ over $\mathbb{F}_{2^n}$, the following are equivalent:
  1. $c_f((x, x_1), (y, y_1)) = f(x + y) + f(x) + f(y) + f(x_1 y + y_1 x)$ defines a parallelism;
  2. $f$ is an APN permutation satisfying $f(x) \notin H_x + H_x$ (equivalently
     $f(x) \neq f(x + y) + f(y) + f(x + z) + f(z)$) for all $x \neq 0$, where
     $H_x = \{D_x f(y) : y \in \mathbb{F}_{2^n}\}$;
  3. for $F_{x, a} = \{a, f(x) + a\}$, $|F_{x, a} \cap H_x| = 1$ for all
     $x, a \in \mathbb{F}_{2^n}$.
- **Discrepancies**:
  - **Normalization $f(0) = 0$ (or $f(x) + f(0)$)**: Because $c_f$ sums four evaluations of $f$ in
    characteristic $2$, $c_{f + c} = c_f$ identically for every constant $c \in \mathbb{F}_{2^n}$.
    Consequently, condition (1) and the derivative sets $H_x$ are invariant under $f \mapsto f + c$,
    whereas $f(x) \notin H_x + H_x$ and $|F_{x, a} \cap H_x| = 1$ are not. Over $\mathbb{F}_8$
    ($n = 3$ odd), $f(x) = x^3 + 1$ has $c_f = c_{x^3}$ and therefore defines the Gold parallelism
    $\Pi_{x^3}$ of $\mathrm{PG}(3, 2)$, and $f$ is an APN permutation; yet at $x = 1 \neq 0$,
    $f(1) = 0 = f(1 + 0) + f(0) + f(1 + 0) + f(0) \in H_1 + H_1$ and
    $|F_{1, 0} \cap H_1| = |\{0\} \cap H_1| = 0 \neq 1$.
  - **Guard $x \neq 0$ in item (3)**: Even when $f$ is quadratic crooked with $f(0) = 0$ (such as
    $f(x) = x^3$ on $\mathbb{F}_8$), at $x = 0$ one has $H_0 = \{f(y + 0) + f(y) : y \in \mathbb{F}_8\} = \{0\}$
    and $F_{0, 1} = \{1, f(0) + 1\} = \{1\}$, so $|F_{0, 1} \cap H_0| = 0 \neq 1$.
- **Verified counterexamples on $\mathbb{F}_8$ (`GaloisField 2 3`)**:
  - `Papers.arxiv_2508_19901.shiftedGold_definesCrookedParallelism_and_mem_sumset_galoisField_three`
    in [`CharacterizationRemarks.lean`](Papers/arxiv_2508_19901/CharacterizationRemarks.lean) ($f(x) = x^3 + 1$ on
    $\mathbb{F}_8$).
  - `Papers.arxiv_2508_19901.goldFunction_coset_inter_card_zero_at_zero_galoisField_three` in
    [`CharacterizationRemarks.lean`](Papers/arxiv_2508_19901/CharacterizationRemarks.lean) ($f(x) = x^3$ on
    $\mathbb{F}_8$ at $x = 0, a = 1$).
- **Amended statements**:
  - Under $f(0) = 0$ (the normalization satisfied by all crooked functions) and restricting item (3)
    to $x \neq 0$, the full three-way equivalence is proved in
    `definesCrookedParallelism_iff_apn_bijective_quad`,
    `definesCrookedParallelism_iff_apn_bijective_notMem_add`, and
    `definesCrookedParallelism_iff_coset_inter_card_eq_one` in
    [`CharacterizationRemarks.lean`](Papers/arxiv_2508_19901/CharacterizationRemarks.lean).
  - For arbitrary $f : F \to F$ without assuming $f(0) = 0$, replacing $f(x)$ with $f(x) + f(0)$
    yields the unconditional equivalences `definesCrookedParallelism_iff_apn_bijective_shifted_quad`,
    `definesCrookedParallelism_iff_apn_bijective_shifted_notMem_add`, and
    `definesCrookedParallelism_iff_shifted_coset_inter_card_eq_one`.

## Source & Attribution

- **Title**: *Line-parallelisms of PG$(n, 2)$ from Preparata-like codes*
- **Author(s)**: Philipp Heering, Vladislav Taranchuk
- **Copyright**: Copyright © 2025 Philipp Heering, Vladislav Taranchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19901 (`arXiv:2508.19901v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 1–6 of `Parallelisms_Vlad_Philipp.tex` (`arXiv:2508.19901`),
  including every definition, lemma, proposition, theorem, corollary, and mathematical remark,
  together with concrete intended-domain witnesses over $\mathbb{F}_8$ (`GaloisField 2 3`) and
  $\mathbb{F}_{32}$ (`GaloisField 2 5`) and boundary counterexamples documented in
  `## Formalization Notes`.
- **Shared mathematical foundations**: Built on `TauCeti` minimum-distance/Hamming carriers
  (`Set.hammingMinDist`, `hammingDist`, `hammingNorm`) and `PaperLib` modules for binary
  Hamming codes (`PaperLib.InformationTheory.Coding.BinaryHamming`), crooked, APN, and Gold
  functions (`PaperLib.FieldTheory.Finite.CrookedFunction`,
  `PaperLib.FieldTheory.Finite.GoldFunction`), and projective spreads, parallelisms, and
  collineations (`PaperLib.LinearAlgebra.Projectivization.Subspace`,
  `PaperLib.LinearAlgebra.Projectivization.Spread`,
  `PaperLib.LinearAlgebra.Projectivization.LineSpread`,
  `PaperLib.LinearAlgebra.Projectivization.Parallelism`,
  `PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice`).

## Section-to-Module Mapping

| Paper Section / Statement | Lean Module | Main Declarations (`Papers.arxiv_2508_19901`) |
|:--- |:--- |:--- |
| §1.2, §3: Preparata-like codes, Theorem 1.1, Corollary 3.1 | [`HammingPartition.lean`](Papers/arxiv_2508_19901/HammingPartition.lean) | `IsPreparataLikeCode`, `hamming_partition_of_preparataLike`, `lineEquivWeightThreeHamming`, `parallelism_of_preparataLike_partition`, `exists_isLineParallelism_of_preparataLike`, `exists_isLineParallelism_of_preparataLike_embed`, `IsPreparataLikeCode.even_of_subset_binaryHammingCode` |
| §1.4: Crooked code $P_f$ (Def. 1.4, L225), Remark L240, Prop. 1.5 (L245) | [`CrookedPreparataCode.lean`](Papers/arxiv_2508_19901/CrookedPreparataCode.lean) | `crookedCoordEquiv`, `crookedCodeWord`, `crookedCode`, `crookedCode_subset_binaryHammingCode`, `isPreparataLikeCode_crookedCode_of_isCrooked`, `isCrooked_of_isPreparataLikeCode_crookedCode`, `isPreparataLikeCode_crookedCode_iff`, `not_isPreparataLikeCode_crookedCode_id_zmodTwo`, `exists_preparataLike_crookedCode_galoisField_three` |
| §1.4, §2: Crooked, APN, & Gold functions, Prop. 2.1, Lemma 2.2, Def. 2.3, Lemma 2.4, Def. 2.5, Lemma 2.6 | `PaperLib` foundations | `FiniteField.IsCrooked`, `FiniteField.IsAPN`, `FiniteField.crookedBilin`, `FiniteField.isCrooked_of_isAPN_of_bijective_of_isBilinearCrookedBilin`, `FiniteField.goldFunction`, `FiniteField.IsCrooked.diffImage_compl_eq_submodule`, `FiniteField.IsCrooked.bijective`, `FiniteField.isAPN_iff_crookedBilin_card`, `Projectivization.exists_isLineSpread_iff_odd`, `Projectivization.IsLineSpread.natCard_filter_le_hyperplane`, `Projectivization.AreEquivalentParallelisms` |
| §1.4, §4: Def. 1.6, Lemma 4.1, Lemma 4.2, Notation 4.3 (`\HH`), Theorem 1.7 | [`CrookedParallelism.lean`](Papers/arxiv_2508_19901/CrookedParallelism.lean) | `crookedColoring`, `crookedColoring_eq_zero_iff`, `crookedLineColoring`, `specialHyperplane`, `crookedParallelism`, `isLineParallelism_crookedParallelism` |
| §1.4, §5: Collineation blocks, Remark L594, Theorem 1.8(1) & Lemma 5.1, Lemmas 5.2–5.6, Prop. 5.7, Theorem 1.8(2), §6 linear accomplices (L819–821) | [`EquivalenceCriterion.lean`](Papers/arxiv_2508_19901/EquivalenceCriterion.lean) | `blockLinearMap`, `exists_blockLinearMap_of_collineation`, `collineation_stabilizes_specialHyperplane_iff`, `areEquivalentParallelisms_crookedParallelism_iff`, `areEquivalentParallelisms_of_areLinearlyEquivalent`, `crookedColoring_specialHyperplane_image`, `exists_spread_mem_codimTwo_not_subset`, `collineation_mapSubspace_specialHyperplane_eq`, `exists_intersecting_lines_le_specialHyperplane`, `sigma_linearEquiv_of_intertwine`, `areEquivalentParallelisms_iff_exists_linear_shift`, `areEquivalentParallelisms_crookedParallelism_iff_areAffineEquivalent`, `areEAEquivalent_add_linear`, `not_areEquivalentParallelisms_of_not_areAffineEquivalent`, `natCard_crookedParallelism_goldFunction_galoisField_three`, `areEquivalentParallelisms_goldFunction_shift_galoisField_five` |
| §6: Concluding remarks on $c_f$-parallelism characterizations (L807–815) and $\mathbb{F}_8$ boundary counterexamples | [`CharacterizationRemarks.lean`](Papers/arxiv_2508_19901/CharacterizationRemarks.lean) | `rawCrookedLineColoring`, `DefinesCrookedParallelism`, `definesCrookedParallelism_of_isCrooked`, `definesCrookedParallelism_iff_apn_bijective_quad`, `definesCrookedParallelism_iff_apn_bijective_notMem_add`, `definesCrookedParallelism_iff_coset_inter_card_eq_one`, `definesCrookedParallelism_iff_apn_bijective_shifted_quad`, `definesCrookedParallelism_iff_apn_bijective_shifted_notMem_add`, `definesCrookedParallelism_iff_shifted_coset_inter_card_eq_one`, `shiftedGold_definesCrookedParallelism_and_mem_sumset_galoisField_three`, `goldFunction_coset_inter_card_zero_at_zero_galoisField_three` |
