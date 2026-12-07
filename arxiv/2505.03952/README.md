# Formalization of `arXiv:2505.03952v1`: *Some results on perfect codes in Cayley sum graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing `main.tex` (`arXiv:2505.03952v1`) under standard Lean axioms, together with compiling counterexamples on genuine carriers satisfying all standing assumptions and exact repaired characterizations.

### 1. Regularity criterion for $\mathrm{CS}(G, X)$ (Section 1, lines 91–93)

- **Source statement**: $\mathrm{CS}(G, X)$ is regular if and only if either $X$ is square-free in $G$ or $X$ *consists of* all squares of $G$.
- **Note**: For a normal subset $X \subseteq G$, the degree of $g \in G$ is $|X|$ when $g^2 \notin X$ and $|X| - 1$ when $g^2 \in X$. Thus regularity on a finite group holds if and only if $X$ is square-free or *contains* all squares of $G$ (`{x : G | IsSquare x} ⊆ X`), not only when $X$ equals the set of squares.
- **Counterexample & repair (`CayleySumGraph.lean`)**:
  - Counterexample (`quaternionGroup_two_regular_cayleySumGraph_counterexample`): in $Q_8$ (`QuaternionGroup 2`), the normal subset $X = \{1, a, a^2, a^3\}$ contains both squares $\{1, a^2\}$ as well as non-squares $\{a, a^3\}$, so $\mathrm{CS}(Q_8, X)$ is $3$-regular even though $X$ is neither square-free nor equal to $\{x \in Q_8 \mid \mathrm{IsSquare}\, x\}$.
  - Exact characterization: `exists_isRegularOfDegree_cayleySumGraph_iff`.

### 2. Total perfect code characterization when $1 \in Y$ (Section 3 Lemma 10, lines 360–362)

- **Source statement**: $H \le G$ is a subgroup total perfect code of some Cayley sum graph of $G$ if and only if there exists a normal subset $Y$ of $G$ that is a left transversal of $H$ in $G$ and meets $H$ in a unique non-square element of $H$.
- **Note**: Section 1 defines $\mathrm{CS}(G, X)$ without requiring $1 \notin X$, whereas the cited Lemma 4.1 of Zhang (2024) assumes $1 \notin Y$. When $1 \in Y$ is permitted, $H \cap Y = \{1, z\}$ can contain both $1$ and an involution/square-containing element $z$, allowing $H$ to be a subgroup total perfect code of $\mathrm{CS}(G, Y)$ even when every normal element in $H$ is a square.
- **Counterexample & repair (`CayleySumGraph.lean`)**:
  - Counterexample (`quaternionGroup_two_counterexample_totalPerfectCode`): in $G = Q_8$ (`QuaternionGroup 2`) with $H = \top$, taking $Y = \{1, a^2\}$ makes $H$ a subgroup total perfect code of $\mathrm{CS}(Q_8, Y)$, even though no normal left transversal of $Q_8$ meets $Q_8$ in a single non-square.
  - Exact equivalences: `exists_isNormalSubset_one_notMem_isTotalPerfectCode_iff` (for $1 \notin Y$) and `isTotalPerfectCode_cayleySumGraph_iff` (general case allowing $1 \in Y$ or $1 \notin Y$).

### 3. Normal subgroup criteria when $G / H$ is nonabelian (Section 2 Theorems 4 & 6, `\label{xh}` lines 226–246, `\label{xH}` lines 250–304)

- **Source statements**: For a normal subgroup $H \trianglelefteq G$, Theorem 4 asserts $H$ is a subgroup perfect code of $G$ iff for all $x \in G$, $[x, G] \subseteq H$ implies $xh \in Z(G)$ for some $h \in H$; Theorem 6 asserts $H$ is not a subgroup perfect code of $G$ iff there exists a conjugation-invariant left coset $xH$ disjoint from $Z(G)$.
- **Note**: The forward direction of Theorem 4 and the sufficiency direction of Theorem 6 hold unconditionally (`exists_mul_mem_center_of_isSubgroupPerfectCode`, `not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center`). However, when $G / H$ is nonabelian, a left coset $g_i H$ whose conjugation orbit in $G / H$ has size $> 1$ can still have a nontrivial coset stabilizer $\{g \in G \mid [g_i, g] \in H\}$ that does not centralize any element of $g_i H$. Consequently, the set $\{z_i, g_j, g_j^g\}$ constructed in the proof of `\label{xh}` (and $T \cup \{x, x^g\}$ in `\label{xH}`) need not meet each coset uniquely, so the converse of Theorem 4 and the forward direction of Theorem 6 do not hold in general without an additional hypothesis. Note that Theorem 8(ii) (`\label{Qutient}`, line 312), whose proof in the text cites Theorem 6, still holds unconditionally by intersecting lifted normal transversals (`IsSubgroupPerfectCode.of_quotient`).
- **Counterexample & repair (`NormalSubgroups.lean`)**:
  - Counterexample (`permFinFourKleinFour_counterexample`): for $G = S_4$ (`Equiv.Perm (Fin 4)`) and $H = V_4$ (`permFinFourKleinFour`), $H \trianglelefteq G$ satisfies $\forall x \in S_4,\, [x, S_4] \subseteq V_4 \implies \exists h \in V_4,\, xh \in Z(S_4)$ and admits no conjugation-invariant left coset disjoint from $Z(S_4)$, yet $V_4$ is not a subgroup perfect code of $S_4$ (e.g., on the coset $(0\,1)V_4$).
  - Sharp characterizations: `isSubgroupPerfectCode_normal_iff`, `not_isSubgroupPerfectCode_normal_iff`, and `not_isSubgroupPerfectCode_normal_iff_commutator` (using coset-stabilizer centralization for arbitrary groups); and `isSubgroupPerfectCode_normal_iff_of_commutator_le` / `not_isSubgroupPerfectCode_normal_iff_of_commutator_le` (recovering the paper's exact conditions when `commutator G ≤ H`).

### 4. Concrete $V_{8n}$ graphs $\Gamma_0, \Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$ (Section 3 Examples 11–12, lines 365–382)

- **Source statements (`\label{Gamma1-Gamma2}`, lines 373–382)**: Example 12 defines $\Gamma_1' = \mathrm{CS}(V_{8n}, Y_1 \cup Z')$ and $\Gamma_2' = \mathrm{CS}(V_{8n}, Y_2 \cup Z')$ (implicitly treating them alongside $\Gamma_1, \Gamma_2$ as candidates in Theorem 13) and claims that $\langle a^j b\rangle, \langle a^j b^3\rangle$ ($j$ odd) are total perfect codes of $\Gamma_1'$ and perfect codes of $\Gamma_2$.
- **Discrepancies**:
  1. $\Gamma_1'$ and $\Gamma_2'$ are always disconnected for every positive $n$, because $Y_1 \cup Z' \subseteq \langle a^2, ab\rangle \ne V_{8n}$ and $Y_2 \cup Z' \subseteq \langle a^2, b\rangle \ne V_{8n}$.
  2. For every odd $n \ge 1$ and odd $j$, $\langle a^j b\rangle$ and $\langle a^j b^3\rangle$ are **not** total perfect codes of $\Gamma_1'$ (even if $1$ is adjoined to $Y_1 \cup Z'$): $|Y_1 \cup Z'| = 4n - 1 < 4n$, and the element $a$ has no neighbor in $\langle a^j b\rangle$ or $\langle a^j b^3\rangle$.
  3. For every odd $n \ge 1$ and odd $j$, $\langle a^j b\rangle$ and $\langle a^j b^3\rangle$ are **not** perfect codes of $\Gamma_2$: $|(Y_2 \cup Z) \cup \{1\}| = 4n + 1 > 4n$, and the central element $b^2 \notin H$ has no neighbor in $\langle a^j b\rangle$ or $\langle a^j b^3\rangle$.
  - Note: Example 11 (`\label{Gamma0}`, lines 367, 369) also contains minor display typos in the ellipsis lists (`a^3 b^3` duplicated for `a^2 b^3`, and `a^3 b^2` duplicated for `a^2 b^2`); the formalization uses the parity definitions (`v8nX0`) confirmed at line 464.
- **Counterexamples & verifications (`V8nExamples.lean`)**:
  - `not_connected_v8nGamma1Prime`, `not_connected_v8nGamma2Prime`, `not_isTotalPerfectCode_v8nGamma1Prime_ajB`, `not_isTotalPerfectCode_v8nGamma1Prime_ajBCube`, `not_isTotalPerfectCode_v8nGamma1Prime_insert_one_ajB`, `not_isTotalPerfectCode_v8nGamma1Prime_insert_one_ajBCube`, `not_isPerfectCode_v8nGamma2_ajB`, `not_isPerfectCode_v8nGamma2_ajBCube` (alongside full proofs of all valid code claims on $\Gamma_0, \Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$).

### 5. Connected subgroup perfect codes of $V_{8n}$ (Section 3 Theorem 13, lines 384–456, and Theorem 14, line 464)

- **Source statement**: For every odd positive integer $n$, the nontrivial subgroup perfect codes in any connected Cayley sum graph of $V_{8n}$ are limited to $\langle a^n\rangle, \langle a^n b^2\rangle, \langle a^j b\rangle, \langle a^j b^3\rangle$ ($1 \le j < 2n$ odd), and there exist exactly $2n + 2$ such subgroups.
- **Discrepancies**:
  1. *Non-realizability of $\langle a^j b\rangle$ and $\langle a^j b^3\rangle$ in connected Cayley sum graphs*: If $H = \langle a^j b\rangle$ or $\langle a^j b^3\rangle$ ($j$ odd) is a perfect code in $\mathrm{CS}(V_{8n}, X)$ and $X$ is normal, then $a^j b \notin X$ (or $a^j b^3 \notin X$) forces $X \cap Y_1 = \emptyset$; connectivity then forces $Y_2 \subseteq X$, which via coset uniqueness with $H$ forces $X \cap Z = \emptyset$, trapping $X \subseteq \langle a^2, b\rangle \ne V_{8n}$ and contradicting connectivity. (This reflects the fact that $\Gamma_2$ does not admit these subgroups as perfect codes and $\Gamma_2'$ is disconnected.)
  2. *Failure at $n = 1$ ($V_8$)*: When $n = 1$, $Z = \{a, ab^2\} = \{a^n, a^n b^2\}$ is a single conjugacy class, so forcing $a \notin X$ or $ab^2 \notin X$ forces $X \cap Z = \emptyset$. Connectivity then requires both $Y_1 \subseteq X$ and $Y_2 \subseteq X$, giving $|X \cup \{1\}| \ge 5$, contradicting $|X \cup \{1\}| \cdot |H| = 8$ for $|H| \ge 2$. Hence **zero** nontrivial subgroups are perfect codes in connected Cayley sum graphs of $V_8$ (not $2(1) + 2 = 4$).
  3. *Exact count for odd $n \ge 3$*: For every odd $n \ge 3$, only the **2** subgroups $\langle a^n\rangle$ and $\langle a^n b^2\rangle$ occur (not $2n + 2$), realized together in the connected Cayley sum graph $\mathrm{CS}(V_{8n}, Y_1 \cup \{b^2\} \cup (Z \setminus \{a^n, a^n b^2\}))$.
  4. *Order-3 subgroup elimination in proof (line 404 and Theorem 14 line 464)*: In line 404, $|X| + 1 = 8n/3$ does not contradict $|X| \ge 2n$ for $n \ge 3$ (e.g., at $n = 3$, $|X| = 7 \ge 6$), and in Theorem 14 (line 464), knowing only $Y_i \subseteq Y$ does not immediately exclude $|Y| = 2n$. Both are resolved rigorously in Lean by coset collision inside $Y_1$ or $Y_2$ for $\langle a^{2n/3}\rangle$ and by using connectivity to obtain an element of $Y$ outside $Y_i$, giving $|Y \setminus \{1\}| \ge 2n + 1$.
- **Counterexamples & adjusted formulations (`V8nCodes.lean`)**:
  - Sharp upper bound: `eq_an_or_anBSq_of_connected_isPerfectCode`.
  - Refutations for $\langle a^j b\rangle, \langle a^j b^3\rangle$: `not_exists_connected_isPerfectCode_ajB`, `not_exists_connected_isPerfectCode_ajBCube`.
  - $n = 1$ ($V_8$) counterexample & count `0`: `not_exists_connected_isPerfectCode_v8n_one`, `natCard_connectedSubgroupPerfectCodes_v8n_one`.
  - Odd $n \ge 3$ connected witness, characterization, and exact count `2`: `v8nConnPerfectSet`, `connected_cayleySumGraph_v8nConnPerfectSet`, `iff_an_or_anBSq_of_three_le`, `natCard_connectedSubgroupPerfectCodes_of_three_le`.

## Source & Attribution

- **Title**: *Some results on perfect codes in Cayley sum graphs*
- **Author(s)**: Masoumeh Koohestani, Doost Ali Mojdeh, Mohsen Ghasemi, Hassan Khodaiemehr
- **Copyright**: Copyright © 2025 Masoumeh Koohestani, Doost Ali Mojdeh, Mohsen Ghasemi, Hassan Khodaiemehr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03952 (`arXiv:2505.03952v1`, formalized from `arXiv:2505.03952v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This development formalizes the entire mathematical content of `main.tex` (`arXiv:2505.03952v1`), including Sections 1–4 (definitions, regularity criterion, subgroup perfect codes and normal subgroup / quotient theorems, the group $V_{8n}$ presentation, Examples 11–12, Theorems 13–14, and all Appendix computations). Every declaration is wrapped inside `namespace Papers.arxiv_2505_03952` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatizations.

Where compiled statements in the preprint contain edge-case discrepancies (in Section 1 regularity, Lemma 10 for $1 \in Y$, Theorems 4 and 6 on nonabelian quotients, Example 12 connectivity and code claims, and Theorem 13 at $\langle a^j b\rangle, \langle a^j b^3\rangle$ and $n = 1$), both compiling counterexamples on genuine carriers and sharp repaired equivalences are proved; see `## Formalization Notes`.

## Module Map

| Module | Summary |
|:--- |:--- |
| [CayleySumGraph.lean](Papers/arxiv_2505_03952/CayleySumGraph.lean) | `IsTotalPerfectCode`, `IsSquareFreeSubset`, `IsNormalSubset`, `cayleySumGraph`, regularity characterization (`Q_8` counterexample), left-transversal criteria (Lemmas 1 & 10), and connectivity criterion (Lemma 9). |
| [NormalSubgroups.lean](Papers/arxiv_2505_03952/NormalSubgroups.lean) | Subgroup restriction (Lemma 2), $D_{2(4k+2)}$ and $D_{12}$ worked examples & cycle graph isomorphism (Example 3, Figs. 1–2), normal subgroup criteria (Theorems 4 & 6, Remarks 5 & 7, $S_4/V_4$ counterexample & adjusted formulations), and quotient correspondence (Theorem 8). |
| [V8nStructure.lean](Papers/arxiv_2505_03952/V8nStructure.lean) | Semidirect product construction `V8nGroup n`, presentation isomorphism `v8nPresentedMulEquiv`, normal form `v8nElem`, element orders, involution count ($2n+3$), cyclic subgroups, maximal abelian subgroup, and center. |
| [V8nConjugacy.lean](Papers/arxiv_2505_03952/V8nConjugacy.lean) | Appendix commutation laws (`a^i b^j`), explicit conjugacy formulas, conjugacy classes of $V_{8n}$, canonical normal subsets $Y_1, Y_2, X_0, Z, Z'$, and cardinalities. |
| [V8nSubgroups.lean](Papers/arxiv_2505_03952/V8nSubgroups.lean) | Index-two parity subgroups $\langle a^2, b\rangle, \langle a^2, ab\rangle$, generation lemmas, classification of order-2 and order-3 subgroups, `v8nCandidateSubgroups n` ($2n+2$), and Appendix left cosets `(4)`–`(8)`. |
| [V8nExamples.lean](Papers/arxiv_2505_03952/V8nExamples.lean) | Graph isomorphism $\Gamma_0 \simeq_g K_{4n,4n}$ (Example 11), $\Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$ definitions, connectivity/disconnectedness, valid code verifications, and Example 12 refutations. |
| [V8nCodes.lean](Papers/arxiv_2505_03952/V8nCodes.lean) | Theorems 13 and 14, $\langle a^j b\rangle, \langle a^j b^3\rangle$ and $n = 1$ ($V_8$) counterexamples, sharp $n \ge 3$ cardinality-2 characterization (`v8nConnPerfectSet`), and joint non-vacuity on $V_{24}$. |

## Correspondence with Compiled TeX

- **Section 1** (`main.tex` lines 78–94): `IsTotalPerfectCode`, `IsSquareFreeSubset`, `IsNormalSubset`, `cayleySumGraph`, `perfectCodes`, `totalPerfectCodes`, `IsSubgroupPerfectCode`, `IsSubgroupTotalPerfectCode`, `neighborSet_cayleySumGraph`, `exists_isRegularOfDegree_cayleySumGraph_iff`, and `quaternionGroup_two_regular_cayleySumGraph_counterexample`.
- **Lemma 1**: `isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement`.
- **Lemma 2**: `isSubgroupPerfectCode_iff_forall_subgroupOf`, `IsSubgroupPerfectCode.subgroupOf`.
- **Example 3 & Figures 1–2**: `dihedralEvenOddConnSet`, `isPerfectCode_dihedralEvenOddConnSet`, `isRegularOfDegree_five_cayleySumGraph_dihedralEvenOddConnSet_one`, `cayleySumGraphDihedralRotationsSixIsoCycleSix`, `image_cayleySumGraphDihedralRotationsSixIsoCycleSix_antipodal`.
- **Theorems 4 & 6 and Remarks 5 & 7**: `exists_mul_mem_center_of_isSubgroupPerfectCode`, `isSubgroupPerfectCode_normal_iff`, `isSubgroupPerfectCode_normal_iff_of_commutator_le`, `isSubgroupPerfectCode_of_commGroup`, `not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center`, `not_isSubgroupPerfectCode_normal_iff`, `not_isSubgroupPerfectCode_normal_iff_commutator`, and `permFinFourKleinFour_counterexample`.
- **Theorem 8**: `IsSubgroupPerfectCode.map_quotientMk'`, `IsSubgroupPerfectCode.of_quotient`, `isSubgroupPerfectCode_quotient_iff`.
- **Lemma 9**: `connected_cayleySumGraph_iff`, `connected_cayleySumGraph_iff_of_finite`.
- **Lemma 10**: `exists_isNormalSubset_one_notMem_isTotalPerfectCode_iff`, `isTotalPerfectCode_cayleySumGraph_iff`, `quaternionGroup_two_counterexample_totalPerfectCode`.
- **Example 11**: `v8nGamma0`, `v8nGamma0IsoCompleteBipartiteFin`, `connected_v8nGamma0`, `natCard_neighborSet_v8nGamma0`, `isTotalPerfectCode_v8nGamma0_ajB`, `isTotalPerfectCode_v8nGamma0_ajBCube`.
- **Example 12**: `v8nGamma1`, `v8nGamma1Prime`, `v8nGamma2`, `v8nGamma2Prime`, `connected_v8nGamma1`, `connected_v8nGamma2`, `not_connected_v8nGamma1Prime`, `not_connected_v8nGamma2Prime`, valid code lemmas and refutations.
- **Theorem 13**: `mem_v8nCandidateSubgroups_of_connected_isPerfectCode`, `eq_an_or_anBSq_of_connected_isPerfectCode`, `not_exists_connected_isPerfectCode_ajB`, `not_exists_connected_isPerfectCode_ajBCube`, `not_exists_connected_isPerfectCode_v8n_one`, `natCard_connectedSubgroupPerfectCodes_v8n_one`, `iff_an_or_anBSq_of_three_le`, `natCard_connectedSubgroupPerfectCodes_of_three_le`.
- **Theorem 14**: `mem_v8nCandidateSubgroups_of_connected_isTotalPerfectCode`, `mem_v8nCandidateSubgroups_iff_exists_connected_isTotalPerfectCode`, `natCard_connectedSubgroupTotalPerfectCodes_v8n`.
- **Appendix**: `v8nA_zpow_mul_v8nB_zpow_comm`, `conjClassV8n_*`, `leftCoset_v8nSubgroup*`.

## Upstream Dependencies

- `PaperLib.Combinatorics.Domination.PerfectCode` (`SimpleGraph.IsPerfectCode`)
- `PaperLib.Combinatorics.TotalDomination.Basic` (`SimpleGraph.IsTotalDominatingSet`)
- `TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic` (`TauCeti.dihedralRotations`, `TauCeti.dihedralRotationsMulEquiv`)
- `Mathlib` group theory, simple graph connectivity/isomorphisms, `ZMod`, and cardinality libraries.

## Build & Check

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2505_03952'
```
