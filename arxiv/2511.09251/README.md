# Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller Sub-packetization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.09251v1` proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The main theorems of Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`) — Theorems 2, 3, 6, 7, 8, 9, Proposition 1, and Proposition 10 — hold as stated and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three localized intermediate statements and display equations in the compiled source (`Generic_Construction_of_Optimal-Access_Binary_MDS_Array_Codes_with_Smaller_Sub-packetization.tex`, `arXiv:2511.09251v1`) require minor clarifications relative to their literal printed wording. Each discrepancy is witnessed by a compiling binary (`ZMod 2`) counterexample in `Papers/arxiv_2511_09251/BinaryInstantiations.lean` satisfying all standing assumptions of the corresponding generic construction, paired with the exact amended theorem used in the proofs.

---

### 1. Literal matrix-membership definition of $\mathcal{U}^{(a)}$ and $\mathcal{J}^{(a)}(j)$ in Section III-B and Lemma 4

- **Source location**: `arXiv:2511.09251v1`, Section III-B, lines 517–558 (Eq. (11), Eq. (13), and Lemma 4 / Eq. (14)).
- **Note**: Eq. (11) defines $\mathbf{L}_j = [\mathbf{A}_{0, \sigma(j)}^{\rm T} \cdots \mathbf{A}_{r-1, \sigma(j)}^{\rm T}]^{\rm T}$ for $0 \le j \le (g + 1)s$ using the modular reduction $\sigma(j) = j \bmod (k + r)$. Lines 535–537 then define $\mathcal{U}^{(a)} \subseteq \{0, \dots, (g + 1)s - 1\}$ and $\mathcal{J}^{(a)}(j)$ by testing whether a nonzero block column of $\mathbf{H}''^{(a)}$ belongs as a matrix to $\{\mathbf{L}_j, \mathbf{L}_j\mathbf{\Psi}_1, \mathbf{L}_j\mathbf{\Psi}_2, \mathbf{L}_j\mathbf{\Psi}_3, \mathbf{L}_j\mathbf{\Psi}_4\}$. Whenever $s \nmid (k + r)$, the range $\{0, \dots, (g + 1)s - 1\}$ strictly exceeds $k + r - 1$, so $\sigma(k + r) = 0 = \sigma(0)$ and $\mathbf{L}_{k + r} = \mathbf{L}_0$ identically. Consequently, whenever $0$ appears among the selected columns $\{j_0, \dots, j_{r-1}\}$, both $0$ and $k + r$ belong to the literal matrix-membership set $\mathcal{U}^{(a)}$ for every $a \in \{0, \dots, l' - 1\}$, forcing $|\mathcal{U}^{(a)}| \ge r + 1$ for all $a$ (so $\min_a |\mathcal{U}^{(a)}| \neq r$) and making the literal fibers $\mathcal{J}^{(a)}(0) = \mathcal{J}^{(a)}(k + r)$ coincide (failing to be pairwise disjoint in Eq. (13)).
- **Binary counterexample**: `Papers.arxiv_2511_09251.counterexample_literal_matrix_colSet` in `Papers/arxiv_2511_09251/BinaryInstantiations.lean` instantiates Generic Construction 1 over `ZMod 2` at $(K, k, r, s, m) = (3, 3, 2, 2, 3)$ (satisfying $1 \le s \le r$ and $r < k \le K$, with a binary Vandermonde MDS base code and full-rank $\mathbf{\Psi}_1, \dots, \mathbf{\Psi}_4$ and $2m \times 2m$ pair matrix) and column selection $(j_0, j_1) = (0, 1)$, proving that for every $a \in \mathrm{Fin}\; 8$, $\{0, 1, 5\} \subseteq \mathcal{U}_{\mathrm{lit}}^{(a)}$, hence $\min_a |\mathcal{U}_{\mathrm{lit}}^{(a)}| \ge 3 \neq 2 = r$, and $\mathcal{J}_{\mathrm{lit}}^{(a)}(0) = \mathcal{J}_{\mathrm{lit}}^{(a)}(5) \neq \emptyset$.
- **Formalized statement**: Appendices A–B (lines 856–858 and 956) implicitly index $\mathcal{U}^{(a)}$ and $\mathcal{J}^{(a)}(j)$ by the unreduced syntactic column index $v_h s + w \in \{0, \dots, (g + 1)s - 1\}$ before applying $\sigma$. Formalized as `code1ColSet` and `code1ColFiber` in `Papers/arxiv_2511_09251/Construction1MDS.lean`, the partition identity (`code1ActiveCols_eq_biUnion_fiber`, `pairwiseDisjoint_code1ColFiber`) and minimum cardinality $\min_a |\mathcal{U}^{(a)}| = r$ (`code1_min_colSet_card`) hold unconditionally.

---

### 2. Single-row versus global block-row kernel hypothesis in Lemma 5

- **Source location**: `arXiv:2511.09251v1`, Section III-B, lines 566–572 (Lemma 5) versus Appendix B, lines 917–961.
- **Note**: Lemma 5 is stated for an individual slice index $a \in \{0, \dots, l' - 1\}$ as $\mathbf{H}''^{(a)}[\mathbf{x}_0^{\rm T} \cdots \mathbf{x}_{rl'-1}^{\rm T}]^{\rm T} = \mathbf{0} \implies \mathbf{x}_t = \mathbf{0}$ for all $t \in \mathcal{J}^{(a)}$. Because $\mathbf{H}''^{(a)}$ imposes only $rm$ scalar equations while $|\mathcal{J}^{(a)}|$ can exceed $r$ (so the active block variables have dimension $|\mathcal{J}^{(a)}| m > rm$), the single-slice condition $\mathbf{H}''^{(a)}\mathbf{x} = \mathbf{0}$ alone does not force $\mathbf{x}_t = \mathbf{0}$ on $\mathcal{J}^{(a)}$. The proof in Appendix B (lines 917–928 and 957–961) in fact invokes $\mathbf{H}''^{(a')}\mathbf{x} = \mathbf{0}$ at companion rows $a' = a(v_h, u_h)$ and $a' = a(v_h, \alpha)$ coming from the full system $\mathbf{H}''\mathbf{x} = \mathbf{0}$ (Eq. (10)).
- **Binary counterexample**: `Papers.arxiv_2511_09251.counterexample_singleRow_kernel_activeCols` in `Papers/arxiv_2511_09251/BinaryInstantiations.lean` exhibits, on the same $(K, k, r, s, m) = (3, 3, 2, 2, 3)$ binary (`ZMod 2`) Generic Construction 1 code with $(j_0, j_1) = (0, 1)$ and $a = 0$, a block vector $\mathbf{x}$ annihilating $\mathbf{H}''^{(0)}$ (both in `code1BlockEntry` and `code1SubmatrixBlockRow` form) while $(1, 0) \in \mathcal{J}^{(0)}$ (`code1ActiveCols`) and $\mathbf{x}_{1, 0} \neq \mathbf{0}$.
- **Formalized statement**: Under the global block-row kernel hypothesis $\forall a',\, \mathbf{H}''^{(a')}\mathbf{x} = \mathbf{0}$ (equivalently $\mathbf{H}''\mathbf{x} = \mathbf{0}$), `code1_eq_zero_on_activeCols` in `Papers/arxiv_2511_09251/Construction1MDS.lean` proves $\mathbf{x}_t = \mathbf{0}$ for all $a$ and all $t \in \mathcal{J}^{(a)}$, from which Theorem 2 (`code1_isMDSArrayCode`) follows directly.

---

### 3. Clerical transcription discrepancies in the summed block-row display Eq. (52) (Appendix E)

- **Source location**: `arXiv:2511.09251v1`, Appendix E, lines 1261–1275 (Eq. (52)).
- **Note**: When summing the preceding block-row parity-check equation in Appendix E over the $s$ rows $a(v, 0), a(v, 1), \dots, a(v, s - 1)$ (for $a$ with $a_v = 0$), the printed display Eq. (52) contains three transcription errors:
  1. In the $v' \neq v$ sums (lines 1266–1267), the chunk shift is printed as $w s^{v - 1}$ instead of $w s^v$ (matching the chunk-sum definition in Section IV-B, line 755).
  2. In the $v' \neq v$ sums (lines 1266–1267), the $(s + 1)$-st node summand $\mathbf{A}_{i, 2 v' s + s + a_{v'}} \sum_{w = 0}^{s - 1} \mathbf{c}_{v'(s + 1) + s, a + w s^v}$ from the preceding block-row equation (whose chunk sum belongs to the downloaded helper set $\mathcal{M}_{v'(s + 1) + s}^{(v, s)}$) is omitted.
  3. In the group-$v$ underlined terms $\mathbf{b}_{u'}$ (lines 1268–1270 and 1275), bare digit indices $w$, $u'$, and $u' + w$ appear in place of $a(v, w)$, $a(v, u')$, and $a(v, u' + w)$ (which agree only when $a = 0$).
- **Binary counterexample**: `Papers.arxiv_2511_09251.counterexample_literal_summedBlockRow` in `Papers/arxiv_2511_09251/BinaryInstantiations.lean` instantiates Generic Construction 2 over `ZMod 2` at $(K, k, r, s, m) = (8, 5, 4, 2, 4)$ (satisfying $r = 4 \ge 4$ even, $s = r / 2 = 2$, $r < k = 5$, $(s + 1) \mid (k + r)$, and $k \le \lfloor (s + 1)(K + r) / r \rfloor - r$) and constructs a genuine codeword $\mathbf{c} \in \mathcal{C}_2$ whose literal Eq. (52) left-hand side at $v = 1$ and $a = 0$ is nonzero for some parity row $i \in \mathrm{Fin}\; 4$.
- **Formalized statement**: `code2_summed_blockRow_eq_zero` in `Papers/arxiv_2511_09251/Construction2Repair.lean` proves the exact summed block-row identity with `finReplaceDigit a v w` ($a + w s^v$) and the $v' \neq v$ group-final node summand included, from which the subsequent reduced block-row equation in Appendix E, Theorem 9 (`code2_hasLinearRepair`), and Theorem 8 (`code2_hasOptimalRepairBandwidth`) follow without any change to their statements.

## Source & Attribution

- **Title**: *Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller Sub-packetization*
- **Author(s)**: Lan Ma, Qifu Tyler Sun, Shaoteng Liu, Liyang Zhou
- **Copyright**: Copyright © 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, Liyang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09251 (`arXiv:2511.09251v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and examples of `arXiv:2511.09251v1` are formalized inside `namespace Papers.arxiv_2511_09251` on top of the shared array-code framework (`TauCeti.LinearArrayCode`, `TauCeti.arrayCheckedBy`, `TauCeti.IsMDSArrayCode`, `TauCeti.HasLinearRepair`, `TauCeti.IsMSRCode`, and the cut-set bound `TauCeti.IsMDSArrayCode.cutSet_bound`) and Mathlib linear algebra and finite fields.

- **Field generality**: While the paper targets binary array codes over $\mathbb{F}_2$, the generic MDS, optimal-access, optimal-repair, and average-access theorems hold over an arbitrary field `F` and are instantiated concretely over `ZMod 2` via `GaloisField 2 m` Vandermonde base codes and full-rank coefficient matrices in `BaseCodeInstantiation.lean` and `BinaryInstantiations.lean`.
- **Statement notes**: Three localized statement/display discrepancies in intermediate steps of `arXiv:2511.09251v1` (Lemma 4, Lemma 5, and an Appendix E display equation) do not affect any of the main theorems and are documented with compiling `ZMod 2` counterexamples and amended formulations in `## Formalization Notes`.

## Source-to-Lean Correspondence

In the compiled IEEEtran source, propositions and lemmas share the `theorem` counter (`Proposition 1`, `Theorem 2`, `Theorem 3`, `Lemma 4`, `Lemma 5`, `Theorem 6`, `Theorem 7`, `Theorem 8`, `Theorem 9`, `Proposition 10`), while generic constructions and examples maintain separate counters (`Generic Construction 1–2`, `Example 1–3`).

| Compiled Source Item | Module | Main Lean Declaration(s) |
|:--- |:--- |:--- |
| Notation ($s$-ary expansion, $a(v, u)$) | `Preliminaries.lean` | `sDigit`, `sum_sDigit_mul_pow`, `replaceDigit`, `finReplaceDigit`, `sDigit_filter_card` |
| Section II-A, Proposition 1 | `Preliminaries.lean` | `blockMatrix`, `mem_arrayCheckedBy_blockMatrix_iff`, `prop_pre_MDS`, `prop_pre_MDS_injective` |
| Section II-B (cut-set optimality) | `Preliminaries.lean` | `HasDirectAccessRepair`, `HasLinearDirectAccessRepair`, `IsOptimalAccessNode`, `HasOptimalAccessBandwidth`, `IsOptimalRepairNode`, `HasOptimalRepairBandwidth`, `IsOptimalAccessNode.optimal_of_hasExactRepair`, `IsOptimalRepairNode.optimal_of_hasExactRepair` |
| Generic Construction 1 | `Construction1.lean` | `code1GridLen`, `code1Subpacket`, `code1BlockEntry`, `code1ParityCheck`, `code1`, `code1_blockRow_sum_eq_zero` |
| Theorem 2 (MDS property of $\mathcal{C}_1$) | `Construction1MDS.lean` | `code1_isMDSArrayCode` |
| Theorem 3 (optimal access of $\mathcal{C}_1$) | `Construction1Access.lean` | `code1_hasOptimalAccessBandwidth`, `code1_optimalAccess_designated_free` |
| Example 1 | `Examples.lean` | `example1BlockEntry`, `code1BlockEntry_eq_example1BlockEntry`, `example1_mds_and_optimalAccess` |
| Example 2 | `Examples.lean` | `example2BlockEntry`, `tangLambda`, `tangLambda_rank`, `tangLambdaBar_rank`, `evenoddBaseBlock`, `houLambda`, `houLambdaBar`, `example1_ne_example2` |
| Lemma 4 (repaired syntactic $\mathcal{U}^{(a)}$) | `Construction1MDS.lean` | `code1ColSet`, `code1ColSet_card_ge`, `exists_code1ColSet_card_eq`, `code1_min_colSet_card` |
| Lemma 5 (global kernel hypothesis) | `Construction1MDS.lean` | `code1ActiveCols`, `code1W1`, `code1W2`, `code1W3`, `code1_eq_zero_on_activeCols` |
| Theorem 6 (node recovery in $\mathcal{C}_1$) | `Construction1Access.lean` | `code1AccessedCoords`, `code1HelperFinset`, `code1_hasLinearDirectAccessRepair`, `code1_hasDirectAccessRepair` |
| Example 3 (node `2` repair in $(5, 3, 8m)$ $\mathcal{C}_1$) | `Examples.lean` | `example3_code1ChunkIndices`, `example3_node2_row0_eq`, `example3_node2_row1_eq`, `example3_node2_row4_eq`, `example3_node2_row5_eq`, `example3_node2_chunkPair_unique` |
| Generic Construction 2 | `Construction2.lean` | `code2GroupCount`, `code2GridLen`, `code2Subpacket`, `code2BlockEntry`, `code2ParityBlock_last_eq_kronecker`, `code2`, `code2_blockRow_sum_eq_zero` |
| Theorem 7 (MDS property of $\mathcal{C}_2$) | `Construction2MDS.lean` | `code2ColSet`, `inf_code2ColSet_card_eq_r`, `code2_eq_zero_on_activeCols`, `code2_isMDSArrayCode`, `code2_isMDSArrayCode_even` |
| Theorem 8 (optimal repair of $\mathcal{C}_2$) | `Construction2Access.lean`, `Construction2Repair.lean` | `code2_isOptimalAccessNode_of_mod_lt`, `code2_isOptimalRepairNode`, `code2_hasOptimalRepairBandwidth` |
| Theorem 9 (node recovery in $\mathcal{C}_2$) | `Construction2Access.lean`, `Construction2Repair.lean` | `code2_hasLinearDirectAccessRepair_of_mod_lt`, `code2_summed_blockRow_eq_zero`, `code2_hasLinearRepair_of_mod_eq`, `code2_hasLinearRepair` |
| Proposition 10 (average access of $\mathcal{C}_2$) | `Construction2Repair.lean` | `essentialCoords`, `code2RepairHelperMap`, `code2RepairHelperMap_recovers`, `code2NodeAccessCount`, `code2_average_accessed_symbols` |
| Binary (`ZMod 2`) instantiations & formalization notes counterexamples | `BaseCodeInstantiation.lean`, `BinaryInstantiations.lean` | `binaryVandermondeBase_isMDSArrayCode`, `psiPairMatrix_binaryPsi4_rank`, `binary_code1_instantiation_general`, `exists_binary_code1_strict`, `binary_code2_instantiation_general`, `exists_binary_code2_strict`, `counterexample_literal_matrix_colSet`, `counterexample_singleRow_kernel_activeCols`, `counterexample_literal_summedBlockRow` |

## Module Structure

- `Papers/arxiv_2511_09251.lean`: umbrella export importing all 11 modules below.
- `Papers/arxiv_2511_09251/Preliminaries.lean`: base-$s$ arithmetic, block parity-check matrices, Proposition 1, $2m \times 2m$ coefficient solvers, direct-access and cut-set optimality predicates.
- `Papers/arxiv_2511_09251/Construction1.lean`: Generic Construction 1 parity-check blocks, code definition `code1`, and expanded block-row parity equations.
- `Papers/arxiv_2511_09251/Construction1MDS.lean`: block row permutation $\mathbf{P}$, active column sets, Lemma 4, Lemma 5, and Theorem 2.
- `Papers/arxiv_2511_09251/Construction1Access.lean`: helper subsets, accessed coordinates, Theorem 6, and Theorem 3.
- `Papers/arxiv_2511_09251/Construction2.lean`: Generic Construction 2 parity-check blocks, Kronecker-product characterization of the $(s + 1)$-st node per group, code definition `code2`, and expanded block-row parity equations.
- `Papers/arxiv_2511_09251/Construction2MDS.lean`: primary column indices, active column sets, cardinality minimum $r$, strong induction, and Theorem 7.
- `Papers/arxiv_2511_09251/Construction2Access.lean`: group decomposition, helper subsets, accessed coordinates, and direct-access recovery for the first $s$ nodes per group.
- `Papers/arxiv_2511_09251/Construction2Repair.lean`: zero-digit linear chunk-sum helper maps, repaired summed block-row equation, group-final recovery, Theorem 9, Theorem 8, and Proposition 10 via essential coordinate support.
- `Papers/arxiv_2511_09251/BaseCodeInstantiation.lean`: binary (`ZMod 2`) Vandermonde MDS base codes and full-rank coefficient matrices from `GaloisField 2 m`.
- `Papers/arxiv_2511_09251/Examples.lean`: Examples 1, 2, and 3, including the structural non-coincidence between Construction 1 and the comparison parity-check matrices.
- `Papers/arxiv_2511_09251/BinaryInstantiations.lean`: concrete binary (`ZMod 2`) joint-satisfiability witnesses and compiling counterexamples for `## Formalization Notes`.
